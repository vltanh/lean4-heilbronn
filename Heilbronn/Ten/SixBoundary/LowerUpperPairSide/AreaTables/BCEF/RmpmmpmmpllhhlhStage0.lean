module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLHHLH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhhlhStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((1017907/4000000),(697543/2000000)), ((55369/500000),(71149/250000)), ((128689/250000),(1382651/2000000)), ((304749/500000),(907/1000)), ((55369/500000),(71149/250000)), ((321717/400000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((7211/15625),(88187/125000)), ((126591/500000),(94321/200000)), ((352143/500000),(907/1000)), ((307461/500000),(166669/200000)), ((71/100),(1)), ((80091/500000),(680741/2000000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (1,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false, Bracket.fact (2,4,8) false,
   Bracket.fact (5,8,9) false, Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (4,7,9) true,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (4,6,8) true, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (0,2,6) true, Bracket.fact (1,5,6) false,
   Bracket.fact (0,6,8) false, Bracket.fact (0,4,6) false, Bracket.fact (1,6,7) false,
   Bracket.fact (1,6,8) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,9) false,
   Bracket.fact (0,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (6,7,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(238031923/250000000)⟩, ⟨areaIndex (2,3,4),false,(425844163/500000000)⟩, ⟨areaIndex (1,4,9),false,(444631/500000)⟩,
   ⟨areaIndex (1,3,5),false,(494850683/500000000)⟩, ⟨areaIndex (1,3,4),false,(444631/500000)⟩, ⟨areaIndex (1,2,8),false,(7741275043/16000000000)⟩,
   ⟨areaIndex (1,2,4),false,(46447/80000)⟩, ⟨areaIndex (1,2,3),false,(42127429/80000000)⟩, ⟨areaIndex (0,5,9),false,(2982093/4000000)⟩,
   ⟨areaIndex (0,4,9),false,(772359158671/1000000000000)⟩, ⟨areaIndex (0,4,7),false,(526332151453/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(2982093/4000000)⟩,
   ⟨areaIndex (0,3,4),false,(282483562727/400000000000)⟩, ⟨areaIndex (0,2,5),false,(4123193868543/8000000000000)⟩, ⟨areaIndex (0,2,4),false,(4702578389687/8000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(2938756387507/4000000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(1742141168229/4000000000000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(55369/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(512557860837/1000000000000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(41969/100000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(374427382239/500000000000)⟩, ⟨areaIndex (1,3,4),true,(178851/250000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,8),true,(729531534919/2000000000000)⟩, ⟨areaIndex (0,1,9),true,(153842583829/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(43827879689/200000000000)⟩,
   ⟨areaIndex (0,1,7),true,(117073557361/1000000000000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(117516437273/400000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (238031923/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (425844163/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (444631/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (494850683/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (444631/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (7741275043/16000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (46447/80000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (42127429/80000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (2982093/4000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (772359158671/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false false
      [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8])] (526332151453/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (2982093/4000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (282483562727/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (4123193868543/8000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (4702578389687/8000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (2938756387507/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (1742141168229/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (55369/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (512557860837/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,8) false true
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (41969/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (374427382239/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (178851/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (729531534919/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (153842583829/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (43827879689/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (117073557361/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (117516437273/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,3,4,6,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,3,4,6,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨0,4,5,6,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,0,1,2,4⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨3,0,4,5,6⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨3,0,4,5,8⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨5,0,1,3,8⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨5,0,2,3,6⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨5,2,3,4,6⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 0 3 1 5 6 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 0 3 2 4 5 6

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 0 3 4 5 6 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 0 4 2 5 6 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 0 6 1 2 3 4

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 0 8 1 3 5 6

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 0 9 2 4 5 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 1 3 0 4 7 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 1 3 2 4 7 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 1 3 2 5 7 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 1 3 2 6 7 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 2 5 0 4 6 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 2 7 0 1 3 4

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 2 7 0 3 4 5

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 2 7 0 3 4 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 2 8 1 3 7 9

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 5 6 0 2 3 4

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 7 9 0 3 4 5

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (0,2,4,6)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,2,5,6)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,4,6,7)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,4,6,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (1,2,3,7)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (1,3,7,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (1,5,6,7)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (2,4,7,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (2,6,7,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (3,4,7,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def terms53 : SignedPoly := [((1),[(0,3,5),(0,3,4)]), ((-897/1000),[(0,3,5)]), ((897/1000),[(0,4,5)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 0) (b := 3) (c := 4) (d := 5) (sg := true) (ps := [6, 8]) (i := 2) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms54 : SignedPoly := [((1),[(0,3,4),(0,3,5)]), ((-897/1000),[(0,3,4)]), ((897/1000),[(3,4,5)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 3) (b := 0) (c := 5) (d := 4) (sg := false) (ps := [6, 8]) (i := 2) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms55 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms56 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation57 : Relation := .fan (0,2,3) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (0,2,5) 6

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (0,3,9) 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .fan (1,2,3) 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (1,2,5) 6

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (1,2,8) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (1,5,7) 6

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .fan (2,3,6) 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (3,4,7) 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (3,4,9) 8

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨0,2,3,4,5⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨0,3,4,5,6⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨0,3,4,5,9⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨0,3,4,7,9⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨0,3,5,6,9⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨3,0,4,8,9⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨4,0,3,5,9⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 0 3 2 4 5 8

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 0 4 1 2 3 5

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 0 4 2 3 5 6

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 0 6 1 2 3 5

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 2 8 0 1 3 4

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 3 5 0 2 4 8

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .six 7 8 0 1 3 4

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .six 7 8 0 3 4 5

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (0,2,3,4)

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .affine (0,2,3,7)

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .affine (0,2,7,8)

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .affine (0,3,4,7)

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .affine (0,3,4,9)

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .affine (0,3,7,9)

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .affine (0,5,6,8)

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .affine (2,3,4,7)

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .affine (2,4,7,9)

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .affine (2,5,7,9)

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .affine (3,5,7,8)

def clause94 : Clause := [(relation94.index facts true).getD []]

def terms95 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause95 : Clause := [(terms95.index facts).getD []]

theorem clause95_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause95).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms95 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms95,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation96 : Relation := .fan (0,2,8) 7

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .plucker ⟨0,3,4,5,7⟩

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .plucker ⟨0,5,6,7,9⟩

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .six 0 3 2 4 7 8

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .six 2 8 0 3 7 9

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .affine (0,3,5,7)

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .affine (2,3,5,7)

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .plucker ⟨3,0,4,5,7⟩

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .plucker ⟨4,0,3,5,7⟩

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .six 0 4 1 3 5 7

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .six 1 3 0 4 5 9

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .six 2 3 4 5 7 9

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .six 3 7 0 4 5 9

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .six 4 7 1 2 3 5

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .affine (1,3,5,7)

def clause112 : Clause := [(relation112.index facts false).getD []]

def relation113 : Relation := .affine (2,5,7,8)

def clause113 : Clause := [(relation113.index facts true).getD []]

def relation114 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .affine (0,1,3,7)

def clause116 : Clause := [(relation116.index facts false).getD []]

def relation117 : Relation := .affine (0,2,3,5)

def clause117 : Clause := [(relation117.index facts false).getD []]

def relation118 : Relation := .affine (1,3,4,7)

def clause118 : Clause := [(relation118.index facts false).getD []]

def relation119 : Relation := .fan (2,3,4) 7

def clause119 : Clause := [(relation119.index facts true).getD []]

def relation120 : Relation := .fan (2,3,5) 7

def clause120 : Clause := [(relation120.index facts true).getD []]

def relation121 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause121 : Clause := [(relation121.index facts true).getD []]

def relation122 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause122 : Clause := [(relation122.index facts true).getD []]

def relation123 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause123 : Clause := [(relation123.index facts true).getD []]

def relation124 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause124 : Clause := [(relation124.index facts true).getD []]

def relation125 : Relation := .plucker ⟨3,0,2,7,9⟩

def clause125 : Clause := [(relation125.index facts true).getD []]

def relation126 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause126 : Clause := [(relation126.index facts true).getD []]

def relation127 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause127 : Clause := [(relation127.index facts false).getD []]

def relation128 : Relation := .plucker ⟨7,0,1,3,9⟩

def clause128 : Clause := [(relation128.index facts true).getD []]

def relation129 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause129 : Clause := [(relation129.index facts false).getD []]

def relation130 : Relation := .six 0 3 2 5 7 8

def clause130 : Clause := [(relation130.index facts true).getD []]

def relation131 : Relation := .six 0 4 1 3 7 9

def clause131 : Clause := [(relation131.index facts false).getD []]

def relation132 : Relation := .six 0 7 2 3 4 5

def clause132 : Clause := [(relation132.index facts false).getD []]

def relation133 : Relation := .six 3 7 0 1 2 5

def clause133 : Clause := [(relation133.index facts true).getD []]

def relation134 : Relation := .six 4 7 0 2 3 5

def clause134 : Clause := [(relation134.index facts true).getD []]

def relation135 : Relation := .affine (0,1,2,3)

def clause135 : Clause := [(relation135.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   clause53_holds S hs,
   clause54_holds S hs,
   clause55_holds S hs,
   clause56_holds S hs,
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   clause95_holds S hs,
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation127 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation128 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation129 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation130 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation131 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation132 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation133 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation134 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation135 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 63, 59],⟨areaIndex (3,4,6),false,(520209/1000000)⟩⟩, .regular ⟨.polynomial 1,[13, 63, 26],⟨areaIndex (0,4,8),false,(520209/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[13, 64, 26],⟨areaIndex (0,5,8),false,(139881/250000)⟩⟩, .regular ⟨.polynomial 3,[4, 43, 28],⟨areaIndex (2,4,8),false,(665689/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[76, 64, 75, 69, 15],⟨areaIndex (0,1,4),true,(123221/1000000)⟩⟩, .regular ⟨.polynomial 5,[70, 60, 67, 64, 3],⟨areaIndex (0,3,6),true,(28139/200000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 64, 67, 65, 18],⟨areaIndex (0,6,9),true,(175003/1000000)⟩⟩, .regular ⟨.polynomial 7,[67, 0, 66, 64, 16],⟨areaIndex (0,5,6),true,(26159/250000)⟩⟩,
   .regular ⟨.polynomial 8,[61, 46, 60, 49, 8],⟨areaIndex (1,2,4),true,(23581/100000)⟩⟩, .regular ⟨.polynomial 9,[50, 39, 49, 46, 5],⟨areaIndex (2,3,7),true,(109947/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[82, 51, 75, 63, 14],⟨areaIndex (0,2,3),true,(447019/1000000)⟩⟩, .regular ⟨.polynomial 11,[83, 37, 76, 58, 15],⟨areaIndex (0,3,7),true,(82377/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(82377/500000)⟩, ⟨areaIndex (0,2,3),true,(447019/1000000)⟩, ⟨areaIndex (2,3,7),true,(109947/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(23581/100000)⟩, ⟨areaIndex (0,5,6),true,(26159/250000)⟩, ⟨areaIndex (0,6,9),true,(175003/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(28139/200000)⟩, ⟨areaIndex (0,1,4),true,(123221/1000000)⟩, ⟨areaIndex (2,4,8),false,(665689/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(139881/250000)⟩, ⟨areaIndex (0,4,8),false,(520209/1000000)⟩, ⟨areaIndex (3,4,6),false,(520209/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[84, 37, 74, 61, 24],⟨areaIndex (1,3,8),true,(132899/1000000)⟩⟩, .regular ⟨.polynomial 13,[2, 40, 77, 54, 25],⟨areaIndex (2,3,5),true,(740869/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 39, 76, 55, 26],⟨areaIndex (2,3,8),true,(150259/1000000)⟩⟩, .regular ⟨.polynomial 15,[26, 14, 9, 42, 80],⟨areaIndex (3,5,6),false,(67497/125000)⟩⟩,
   .regular ⟨.polynomial 16,[81, 40, 78, 43, 27],⟨areaIndex (3,4,8),true,(49087/500000)⟩⟩, .regular ⟨.polynomial 17,[12, 0, 82, 63, 21],⟨areaIndex (0,4,8),true,(341139/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[78, 36, 76, 37, 16],⟨areaIndex (4,5,9),true,(28139/200000)⟩⟩, .regular ⟨.polynomial 19,[90, 43, 83, 62, 22],⟨areaIndex (0,5,8),true,(73631/200000)⟩⟩,
   .regular ⟨.polynomial 20,[84, 54, 12, 6, 33],⟨areaIndex (3,5,6),true,(275637/1000000)⟩⟩, .regular ⟨.polynomial 21,[7, 42, 55, 48, 5],⟨areaIndex (2,4,5),true,(143617/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[89, 57, 80, 72, 24],⟨areaIndex (0,2,9),true,(60423/500000)⟩⟩, .regular ⟨.polynomial 23,[90, 39, 77, 65, 31],⟨areaIndex (1,7,9),true,(105763/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(105763/1000000)⟩, ⟨areaIndex (0,2,9),true,(60423/500000)⟩, ⟨areaIndex (2,4,5),true,(143617/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(275637/1000000)⟩, ⟨areaIndex (0,5,8),true,(73631/200000)⟩, ⟨areaIndex (4,5,9),true,(28139/200000)⟩,
   ⟨areaIndex (0,4,8),true,(341139/1000000)⟩, ⟨areaIndex (3,4,8),true,(49087/500000)⟩, ⟨areaIndex (3,5,6),false,(67497/125000)⟩,
   ⟨areaIndex (2,3,8),true,(150259/1000000)⟩, ⟨areaIndex (2,3,5),true,(740869/1000000)⟩, ⟨areaIndex (1,3,8),true,(132899/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[82, 40, 78, 5, 32],⟨areaIndex (4,7,9),true,(104123/1000000)⟩⟩, .regular ⟨.polynomial 25,[70, 13, 42, 97, 69, 19, 36],⟨areaIndex (1,6,7),true,(109853/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 20, 47, 15, 60, 91, 37],⟨areaIndex (2,4,6),true,(169439/1000000)⟩⟩, .regular ⟨.polynomial 27,[48, 15, 44, 92, 47, 21, 38],⟨areaIndex (4,6,7),true,(4987/40000)⟩⟩,
   .regular ⟨.polynomial 28,[62, 10, 59, 88, 61, 87, 42],⟨areaIndex (5,6,8),true,(167019/1000000)⟩⟩, .regular ⟨.polynomial 29,[82, 88, 70, 99, 20, 23, 33],⟨areaIndex (0,2,6),true,(69533/500000)⟩⟩,
   .regular ⟨.polynomial 30,[78, 85, 9, 98, 75, 92, 27],⟨areaIndex (1,3,6),true,(247881/1000000)⟩⟩, .regular ⟨.polynomial 31,[9, 85, 51, 8, 68, 88, 40],⟨areaIndex (2,5,7),true,(7213/62500)⟩⟩,
   .regular ⟨.polynomial 32,[7, 104, 86, 81, 90, 79, 42],⟨areaIndex (1,3,9),true,(307153/1000000)⟩⟩, .regular ⟨.polynomial 33,[70, 20, 63, 82, 69, 80, 40],⟨areaIndex (4,7,8),true,(199089/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 21, 64, 82, 67, 81, 41],⟨areaIndex (5,7,8),true,(238297/1000000)⟩⟩, .regular ⟨.polynomial 35,[67, 22, 65, 4, 66, 82, 42],⟨areaIndex (6,7,8),true,(116521/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(116521/1000000)⟩, ⟨areaIndex (5,7,8),true,(238297/1000000)⟩, ⟨areaIndex (4,7,8),true,(199089/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(307153/1000000)⟩, ⟨areaIndex (2,5,7),true,(7213/62500)⟩, ⟨areaIndex (1,3,6),true,(247881/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(69533/500000)⟩, ⟨areaIndex (5,6,8),true,(167019/1000000)⟩, ⟨areaIndex (4,6,7),true,(4987/40000)⟩,
   ⟨areaIndex (2,4,6),true,(169439/1000000)⟩, ⟨areaIndex (1,6,7),true,(109853/1000000)⟩, ⟨areaIndex (4,7,9),true,(104123/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[95, 69, 91, 14, 18, 70, 49],⟨areaIndex (4,6,8),true,(166059/1000000)⟩⟩, .regular ⟨.polynomial 37,[109, 74, 102, 88, 32, 27, 41],⟨areaIndex (0,2,7),true,(118539/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[65, 0, 98, 28, 102, 75, 50],⟨areaIndex (2,5,7),true,(121481/1000000)⟩⟩, .regular ⟨.polynomial 39,[104, 69, 22, 1, 101, 76, 37],⟨areaIndex (2,3,7),true,(81533/500000)⟩⟩,
   .regular ⟨.polynomial 40,[87, 68, 16, 25, 7, 70, 45],⟨areaIndex (3,7,9),true,(109761/1000000)⟩⟩, .regular ⟨.polynomial 41,[30, 62, 82, 33, 106, 75, 55],⟨areaIndex (3,5,6),true,(152029/500000)⟩⟩,
   .regular ⟨.polynomial 42,[107, 58, 69, 96, 102, 1, 53],⟨areaIndex (4,7,9),true,(55933/500000)⟩⟩, .regular ⟨.polynomial 43,[13, 102, 16],⟨areaIndex (0,2,4),true,(80301/200000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 36, 78],⟨areaIndex (0,2,5),true,(168351/500000)⟩⟩, .regular ⟨.polynomial 45,[104, 101, 17],⟨areaIndex (0,4,7),true,(12427/40000)⟩⟩,
   .regular ⟨.polynomial 46,[105, 101, 9],⟨areaIndex (0,4,8),true,(352059/1000000)⟩⟩, .regular ⟨.polynomial 47,[98, 94, 7],⟨areaIndex (1,2,3),true,(174533/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(174533/500000)⟩, ⟨areaIndex (0,4,8),true,(352059/1000000)⟩, ⟨areaIndex (0,4,7),true,(12427/40000)⟩,
   ⟨areaIndex (0,2,5),true,(168351/500000)⟩, ⟨areaIndex (0,2,4),true,(80301/200000)⟩, ⟨areaIndex (4,7,9),true,(55933/500000)⟩,
   ⟨areaIndex (3,5,6),true,(152029/500000)⟩, ⟨areaIndex (3,7,9),true,(109761/1000000)⟩, ⟨areaIndex (2,3,7),true,(81533/500000)⟩,
   ⟨areaIndex (2,5,7),true,(121481/1000000)⟩, ⟨areaIndex (0,2,7),true,(118539/1000000)⟩, ⟨areaIndex (4,6,8),true,(166059/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 48,[95, 24, 7],⟨areaIndex (1,3,9),true,(77131/250000)⟩⟩, .regular ⟨.polynomial 49,[94, 23, 66],⟨areaIndex (1,5,7),true,(295853/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[87, 80, 16],⟨areaIndex (2,4,8),true,(385089/1000000)⟩⟩, .regular ⟨.polynomial 51,[83, 81, 15],⟨areaIndex (2,6,8),true,(302521/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[35, 75, 18],⟨areaIndex (3,4,7),true,(390263/1000000)⟩⟩, .support 53 ⟨areaIndex (0,3,5), areaIndex (0,3,4), areaIndex (0,4,5), (897/1000)⟩ [117, 65] ⟨areaIndex (0,4,5),true,(147613/1000000)⟩,
   .support 54 ⟨areaIndex (0,3,4), areaIndex (0,3,5), areaIndex (3,4,5), (897/1000)⟩ [119, 65] ⟨areaIndex (3,4,5),true,(29299/250000)⟩, .regular ⟨.polynomial 55,[7],⟨areaIndex (1,2,5),true,(174533/500000)⟩⟩,
   .regular ⟨.polynomial 56,[1],⟨areaIndex (2,3,5),false,(220701/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,3,4, false⟩,[70, 91, 49, 27, 122, 98, 2],⟨areaIndex (3,4,6),true,(169189/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[71, 92, 50, 28, 11, 7, 77],⟨areaIndex (4,6,8),true,(49761/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,0,5, true⟩,[71, 1, 118, 53, 123, 5],⟨areaIndex (0,5,6),true,(151/1250)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(151/1250)⟩, ⟨areaIndex (4,6,8),true,(49761/250000)⟩, ⟨areaIndex (3,4,6),true,(169189/500000)⟩,
   ⟨areaIndex (2,3,5),false,(220701/250000)⟩, ⟨areaIndex (1,2,5),true,(174533/500000)⟩, ⟨areaIndex (3,4,5),true,(29299/250000)⟩,
   ⟨areaIndex (0,4,5),true,(147613/1000000)⟩, ⟨areaIndex (3,4,7),true,(390263/1000000)⟩, ⟨areaIndex (2,6,8),true,(302521/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(385089/1000000)⟩, ⟨areaIndex (1,5,7),true,(295853/1000000)⟩, ⟨areaIndex (1,3,9),true,(77131/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,0,2, true⟩,[72, 43, 13, 122, 75, 74],⟨areaIndex (0,2,8),false,(19163/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[73, 44, 14, 123, 17, 62],⟨areaIndex (2,4,8),false,(565317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[73, 20, 2, 56, 135, 14, 6],⟨areaIndex (1,2,6),true,(5713/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[74, 87, 43, 125, 75, 9],⟨areaIndex (0,4,8),false,(127901/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[75, 88, 44, 126, 133, 111, 14],⟨areaIndex (1,7,8),true,(121307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[76, 89, 45, 127, 20, 8],⟨areaIndex (2,5,8),false,(620553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[77, 90, 46, 128, 131, 11],⟨areaIndex (3,4,8),true,(12649/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,0,2, false⟩,[3, 8, 122, 126, 23, 133],⟨areaIndex (0,2,6),true,(139293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,0,3, false⟩,[4, 9, 123, 127, 133, 130],⟨areaIndex (0,3,6),true,(143061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,3,7, true⟩,[5, 10, 124, 128, 57, 16, 92],⟨areaIndex (3,6,7),true,(174953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,5, true⟩,[79, 27, 124, 24, 16, 127],⟨areaIndex (0,5,7),true,(296929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[68, 42, 126, 11, 140, 21, 6],⟨areaIndex (1,6,7),true,(73851/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(73851/500000)⟩, ⟨areaIndex (0,5,7),true,(296929/1000000)⟩, ⟨areaIndex (3,6,7),true,(174953/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(143061/1000000)⟩, ⟨areaIndex (0,2,6),true,(139293/1000000)⟩, ⟨areaIndex (3,4,8),true,(12649/125000)⟩,
   ⟨areaIndex (2,5,8),false,(620553/1000000)⟩, ⟨areaIndex (1,7,8),true,(121307/1000000)⟩, ⟨areaIndex (0,4,8),false,(127901/250000)⟩,
   ⟨areaIndex (1,2,6),true,(5713/31250)⟩, ⟨areaIndex (2,4,8),false,(565317/1000000)⟩, ⟨areaIndex (0,2,8),false,(19163/31250)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[80, 88, 126, 1, 145, 16, 122],⟨areaIndex (1,2,7),true,(62471/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,3, true⟩,[80, 33, 120, 0, 145, 62],⟨areaIndex (0,3,7),true,(84961/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[79, 104, 9, 1, 25, 113, 96],⟨areaIndex (3,7,9),true,(134427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[76, 22, 112, 35, 148, 147, 70],⟨areaIndex (0,1,7),true,(120711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[77, 23, 113, 36, 110, 34, 97],⟨areaIndex (5,6,7),true,(58023/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[15, 43, 107, 114, 33, 143],⟨areaIndex (0,2,7),true,(63029/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[12, 43, 108, 39, 92, 24, 14],⟨areaIndex (0,4,7),false,(92537/200000)⟩⟩, .regular ⟨.polynomial 57,[1, 5, 39],⟨areaIndex (0,2,3),true,(229523/500000)⟩⟩,
   .regular ⟨.polynomial 58,[12, 20, 114],⟨areaIndex (0,2,5),true,(353093/1000000)⟩⟩, .regular ⟨.polynomial 59,[7, 135, 6],⟨areaIndex (0,3,9),true,(397349/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[9, 129, 42],⟨areaIndex (1,2,3),true,(23813/62500)⟩⟩, .regular ⟨.polynomial 61,[20, 128, 117],⟨areaIndex (1,2,5),true,(23051/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(23051/62500)⟩, ⟨areaIndex (1,2,3),true,(23813/62500)⟩, ⟨areaIndex (0,3,9),true,(397349/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(353093/1000000)⟩, ⟨areaIndex (0,2,3),true,(229523/500000)⟩, ⟨areaIndex (0,4,7),false,(92537/200000)⟩,
   ⟨areaIndex (0,2,7),true,(63029/500000)⟩, ⟨areaIndex (5,6,7),true,(58023/500000)⟩, ⟨areaIndex (0,1,7),true,(120711/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(134427/1000000)⟩, ⟨areaIndex (0,3,7),true,(84961/500000)⟩, ⟨areaIndex (1,2,7),true,(62471/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 62,[11, 19, 114],⟨areaIndex (1,2,8),true,(339249/1000000)⟩⟩, .regular ⟨.polynomial 63,[130, 13, 8],⟨areaIndex (1,5,7),true,(89187/250000)⟩⟩,
   .regular ⟨.polynomial 64,[46, 118, 16],⟨areaIndex (2,3,6),true,(431019/1000000)⟩⟩, .regular ⟨.polynomial 65,[20, 110, 53],⟨areaIndex (3,4,7),true,(393281/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[21, 110, 106],⟨areaIndex (3,4,9),true,(35899/125000)⟩⟩, .regular ⟨.polynomial 4,[161, 35, 160, 154, 100],⟨areaIndex (0,1,4),true,(144743/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[10, 36, 9, 155, 101],⟨areaIndex (0,2,4),true,(419581/1000000)⟩⟩, .regular ⟨.polynomial 68,[155, 150, 22, 37, 103],⟨areaIndex (0,5,6),true,(24259/200000)⟩⟩,
   .regular ⟨.polynomial 69,[157, 149, 10, 38, 101],⟨areaIndex (0,3,5),true,(699531/1000000)⟩⟩, .regular ⟨.polynomial 69,[158, 150, 11, 39, 104],⟨areaIndex (0,4,9),true,(90589/125000)⟩⟩,
   .regular ⟨.polynomial 69,[105, 103, 12, 40, 159],⟨areaIndex (0,5,9),false,(149037/200000)⟩⟩, .regular ⟨.polynomial 69,[106, 104, 160, 152, 41],⟨areaIndex (0,3,9),false,(637991/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,9),false,(637991/1000000)⟩, ⟨areaIndex (0,5,9),false,(149037/200000)⟩, ⟨areaIndex (0,4,9),true,(90589/125000)⟩,
   ⟨areaIndex (0,3,5),true,(699531/1000000)⟩, ⟨areaIndex (0,5,6),true,(24259/200000)⟩, ⟨areaIndex (0,2,4),true,(419581/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(144743/1000000)⟩, ⟨areaIndex (3,4,9),true,(35899/125000)⟩, ⟨areaIndex (3,4,7),true,(393281/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(431019/1000000)⟩, ⟨areaIndex (1,5,7),true,(89187/250000)⟩, ⟨areaIndex (1,2,8),true,(339249/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 70,[161, 150, 22, 2, 17],⟨areaIndex (0,3,9),true,(202823/500000)⟩⟩, .regular ⟨.polynomial 71,[28, 154, 0, 5, 108],⟨areaIndex (0,6,9),true,(199171/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[44, 0, 157, 155, 107],⟨areaIndex (0,5,6),true,(12163/100000)⟩⟩, .regular ⟨.polynomial 10,[171, 140, 164, 16, 103],⟨areaIndex (0,2,3),true,(131657/250000)⟩⟩,
   .regular ⟨.polynomial 11,[172, 12, 165, 147, 104],⟨areaIndex (0,3,7),true,(20251/100000)⟩⟩, .regular ⟨.polynomial 12,[173, 34, 163, 150, 113],⟨areaIndex (1,3,8),true,(136307/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[2, 47, 9, 143, 114],⟨areaIndex (2,3,5),true,(774831/1000000)⟩⟩, .regular ⟨.polynomial 13,[115, 46, 3, 48, 10],⟨areaIndex (2,3,4),false,(803003/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 37, 166, 145, 116],⟨areaIndex (2,3,8),true,(41713/250000)⟩⟩, .regular ⟨.polynomial 72,[167, 16, 8, 38, 117],⟨areaIndex (3,8,9),true,(11993/125000)⟩⟩,
   .regular ⟨.polynomial 73,[15, 51, 52, 147, 118],⟨areaIndex (2,4,5),true,(21469/100000)⟩⟩, .regular ⟨.polynomial 74,[16, 40, 172, 56, 3],⟨areaIndex (0,4,8),true,(385689/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(385689/1000000)⟩, ⟨areaIndex (2,4,5),true,(21469/100000)⟩, ⟨areaIndex (3,8,9),true,(11993/125000)⟩,
   ⟨areaIndex (2,3,8),true,(41713/250000)⟩, ⟨areaIndex (2,3,4),false,(803003/1000000)⟩, ⟨areaIndex (2,3,5),true,(774831/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(136307/1000000)⟩, ⟨areaIndex (0,3,7),true,(20251/100000)⟩, ⟨areaIndex (0,2,3),true,(131657/250000)⟩,
   ⟨areaIndex (0,5,6),true,(12163/100000)⟩, ⟨areaIndex (0,6,9),true,(199171/1000000)⟩, ⟨areaIndex (0,3,9),true,(202823/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 75,[54, 19, 14, 53, 120],⟨areaIndex (4,5,9),true,(36059/200000)⟩⟩, .regular ⟨.polynomial 24,[15, 125, 163, 0, 14],⟨areaIndex (4,7,9),true,(22589/200000)⟩⟩,
   .regular ⟨.polynomial 76,[3, 172, 129, 10, 59, 17, 122],⟨areaIndex (2,5,8),true,(479071/1000000)⟩⟩, .regular ⟨.polynomial 77,[28, 57, 8, 21, 27, 176, 114],⟨areaIndex (0,2,4),true,(428767/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[9, 171, 146, 177, 25, 58, 126],⟨areaIndex (3,5,6),true,(170311/500000)⟩⟩, .regular ⟨.polynomial 28,[147, 5, 61, 59, 2, 172, 127],⟨areaIndex (5,6,8),true,(212783/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[31, 15, 11, 184, 30, 45, 117],⟨areaIndex (0,2,6),true,(34589/200000)⟩⟩, .regular ⟨.polynomial 32,[5, 187, 169, 164, 21, 162, 36],⟨areaIndex (1,3,9),true,(18059/50000)⟩⟩,
   .regular ⟨.polynomial 33,[153, 14, 146, 165, 65, 163, 123],⟨areaIndex (4,7,8),true,(218427/1000000)⟩⟩, .regular ⟨.polynomial 37,[189, 154, 182, 44, 27, 77, 121],⟨areaIndex (0,2,7),true,(77387/500000)⟩⟩,
   .regular ⟨.polynomial 38,[63, 0, 64, 78, 25, 155, 130],⟨areaIndex (2,5,7),true,(151889/1000000)⟩⟩, .regular ⟨.polynomial 39,[184, 149, 52, 1, 181, 156, 55],⟨areaIndex (2,3,7),true,(6947/40000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(6947/40000)⟩, ⟨areaIndex (2,5,7),true,(151889/1000000)⟩, ⟨areaIndex (0,2,7),true,(77387/500000)⟩,
   ⟨areaIndex (4,7,8),true,(218427/1000000)⟩, ⟨areaIndex (1,3,9),true,(18059/50000)⟩, ⟨areaIndex (0,2,6),true,(34589/200000)⟩,
   ⟨areaIndex (5,6,8),true,(212783/1000000)⟩, ⟨areaIndex (3,5,6),true,(170311/500000)⟩, ⟨areaIndex (0,2,4),true,(428767/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(479071/1000000)⟩, ⟨areaIndex (4,7,9),true,(22589/200000)⟩, ⟨areaIndex (4,5,9),true,(36059/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 80,[192, 69, 185, 35, 30, 15, 124],⟨areaIndex (0,2,8),true,(419139/1000000)⟩⟩, .regular ⟨.polynomial 81,[9, 145, 70, 28, 0, 66, 64],⟨areaIndex (0,4,8),true,(202977/500000)⟩⟩,
   .regular ⟨.polynomial 82,[194, 5, 187, 57, 32, 145, 126],⟨areaIndex (0,7,8),true,(181971/1000000)⟩⟩, .regular ⟨.polynomial 83,[68, 0, 69, 146, 30, 6, 135],⟨areaIndex (5,7,8),true,(132999/500000)⟩⟩,
   .regular ⟨.polynomial 42,[189, 140, 69, 178, 70, 49, 135],⟨areaIndex (4,7,9),true,(1997/15625)⟩⟩, .regular ⟨.polynomial 84,[139, 190, 21],⟨areaIndex (0,2,3),false,(348413/500000)⟩⟩,
   .regular ⟨.polynomial 85,[8, 25, 6],⟨areaIndex (0,2,3),true,(530959/1000000)⟩⟩, .regular ⟨.polynomial 44,[12, 28, 161],⟨areaIndex (0,2,5),true,(15503/40000)⟩⟩,
   .regular ⟨.polynomial 86,[10, 5, 158],⟨areaIndex (0,2,8),true,(85949/200000)⟩⟩, .regular ⟨.polynomial 87,[194, 28, 50],⟨areaIndex (3,4,7),true,(17353/40000)⟩⟩,
   .regular ⟨.polynomial 88,[195, 33, 139],⟨areaIndex (3,4,9),true,(163643/500000)⟩⟩, .regular ⟨.polynomial 89,[30, 185, 56],⟨areaIndex (0,3,9),true,(429937/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(429937/1000000)⟩, ⟨areaIndex (3,4,9),true,(163643/500000)⟩, ⟨areaIndex (3,4,7),true,(17353/40000)⟩,
   ⟨areaIndex (0,2,8),true,(85949/200000)⟩, ⟨areaIndex (0,2,5),true,(15503/40000)⟩, ⟨areaIndex (0,2,3),true,(530959/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(348413/500000)⟩, ⟨areaIndex (4,7,9),true,(1997/15625)⟩, ⟨areaIndex (5,7,8),true,(132999/500000)⟩,
   ⟨areaIndex (0,7,8),true,(181971/1000000)⟩, ⟨areaIndex (0,4,8),true,(202977/500000)⟩, ⟨areaIndex (0,2,8),true,(419139/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 90,[33, 187, 18],⟨areaIndex (0,5,8),true,(427413/1000000)⟩⟩, .regular ⟨.polynomial 47,[60, 180, 13],⟨areaIndex (1,2,3),true,(391617/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[14, 171, 4],⟨areaIndex (2,3,4),true,(1401/2000)⟩⟩, .regular ⟨.polynomial 50,[172, 165, 18],⟨areaIndex (2,4,8),true,(404427/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[173, 165, 11],⟨areaIndex (2,4,9),true,(19613/62500)⟩⟩, .regular ⟨.polynomial 93,[18, 166, 153],⟨areaIndex (2,5,9),true,(337889/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[162, 161, 14],⟨areaIndex (3,5,7),true,(225999/500000)⟩⟩, .support 53 ⟨areaIndex (0,3,5), areaIndex (0,3,4), areaIndex (0,4,5), (897/1000)⟩ [46, 151] ⟨areaIndex (0,4,5),true,(148789/1000000)⟩,
   .regular ⟨.polynomial 55,[6],⟨areaIndex (1,2,5),true,(391617/1000000)⟩⟩, .regular ⟨.polynomial 95,[34],⟨areaIndex (2,3,4),false,(78531/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,3,4, false⟩,[155, 176, 43, 27, 207, 7, 87],⟨areaIndex (3,4,6),true,(358931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[156, 177, 44, 28, 21, 7, 162],⟨areaIndex (4,6,8),true,(55741/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(55741/250000)⟩, ⟨areaIndex (3,4,6),true,(358931/1000000)⟩, ⟨areaIndex (2,3,4),false,(78531/100000)⟩,
   ⟨areaIndex (1,2,5),true,(391617/1000000)⟩, ⟨areaIndex (0,4,5),true,(148789/1000000)⟩, ⟨areaIndex (3,5,7),true,(225999/500000)⟩,
   ⟨areaIndex (2,5,9),true,(337889/1000000)⟩, ⟨areaIndex (2,4,9),true,(19613/62500)⟩, ⟨areaIndex (2,4,8),true,(404427/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(1401/2000)⟩, ⟨areaIndex (1,2,3),true,(391617/1000000)⟩, ⟨areaIndex (0,5,8),true,(427413/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[157, 178, 45, 29, 50, 7, 35],⟨areaIndex (4,6,9),true,(310039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[84, 175, 22, 27, 13, 184, 39],⟨areaIndex (3,7,9),true,(72421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,0,5, true⟩,[158, 3, 205, 77, 53, 6],⟨areaIndex (0,5,6),true,(122261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, true⟩,[159, 80, 25, 209, 21, 161],⟨areaIndex (0,2,8),false,(18207/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[160, 81, 26, 210, 21, 13],⟨areaIndex (2,3,8),true,(21041/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[161, 82, 27, 211, 17, 18],⟨areaIndex (3,8,9),true,(20941/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,0,9, false⟩,[161, 37, 3, 81, 18, 207],⟨areaIndex (0,6,9),true,(1273/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[162, 175, 18, 213, 163, 11],⟨areaIndex (0,4,8),false,(511457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[163, 176, 19, 214, 76, 199, 66],⟨areaIndex (1,7,8),true,(129357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[164, 177, 20, 215, 25, 96],⟨areaIndex (2,5,8),false,(614207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[58, 8, 208, 53, 227, 20, 204],⟨areaIndex (1,2,7),true,(136529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,0,3, false⟩,[3, 11, 210, 214, 220, 217],⟨areaIndex (0,3,6),true,(71551/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(71551/500000)⟩, ⟨areaIndex (1,2,7),true,(136529/1000000)⟩, ⟨areaIndex (2,5,8),false,(614207/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(129357/1000000)⟩, ⟨areaIndex (0,4,8),false,(511457/1000000)⟩, ⟨areaIndex (0,6,9),true,(1273/6250)⟩,
   ⟨areaIndex (3,8,9),true,(20941/200000)⟩, ⟨areaIndex (2,3,8),true,(21041/125000)⟩, ⟨areaIndex (0,2,8),false,(18207/31250)⟩,
   ⟨areaIndex (0,5,6),true,(122261/1000000)⟩, ⟨areaIndex (3,7,9),true,(72421/500000)⟩, ⟨areaIndex (4,6,9),true,(310039/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 6,0,5, true⟩,[165, 11, 5, 215, 16, 213],⟨areaIndex (0,5,6),true,(61401/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[154, 43, 212, 0, 81, 71, 4],⟨areaIndex (1,6,7),true,(2023/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[165, 38, 205, 3, 228, 43, 2],⟨areaIndex (0,6,7),true,(30027/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[166, 39, 206, 4, 227, 30, 221],⟨areaIndex (0,7,8),true,(194073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[165, 190, 7, 5, 44, 199, 10],⟨areaIndex (3,7,9),true,(147851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[19, 31, 198, 41, 234, 233, 71],⟨areaIndex (0,1,7),true,(128221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[20, 32, 199, 42, 20],⟨areaIndex (3,4,7),false,(103727/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[21, 33, 200, 43, 106, 108],⟨areaIndex (3,5,7),false,(34819/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[22, 34, 201, 44, 198, 51, 185],⟨areaIndex (5,6,7),true,(30581/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[23, 98, 29, 16, 37, 72, 25],⟨areaIndex (0,5,8),true,(28949/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[109, 27, 47, 46, 39, 38],⟨areaIndex (0,2,7),true,(167601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[110, 28, 48, 47, 33, 26],⟨areaIndex (1,2,7),true,(72211/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(72211/500000)⟩, ⟨areaIndex (0,2,7),true,(167601/1000000)⟩, ⟨areaIndex (0,5,8),true,(28949/62500)⟩,
   ⟨areaIndex (5,6,7),true,(30581/250000)⟩, ⟨areaIndex (3,5,7),false,(34819/62500)⟩, ⟨areaIndex (3,4,7),false,(103727/200000)⟩,
   ⟨areaIndex (0,1,7),true,(128221/1000000)⟩, ⟨areaIndex (3,7,9),true,(147851/1000000)⟩, ⟨areaIndex (0,7,8),true,(194073/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(30027/250000)⟩, ⟨areaIndex (1,6,7),true,(2023/12500)⟩, ⟨areaIndex (0,5,6),true,(61401/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[14, 44, 198, 49, 182, 28, 16],⟨areaIndex (0,4,7),false,(114351/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 45, 192, 193, 208, 31, 198],⟨areaIndex (2,8,9),true,(3347/25000)⟩⟩,
   .regular ⟨.polynomial 57,[3, 69, 50],⟨areaIndex (0,2,3),true,(271893/500000)⟩⟩, .regular ⟨.polynomial 58,[56, 14, 205],⟨areaIndex (0,2,5),true,(388747/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[5, 12, 202],⟨areaIndex (0,2,8),true,(227337/500000)⟩⟩, .regular ⟨.polynomial 59,[72, 227, 12],⟨areaIndex (0,3,9),true,(443361/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[6, 221, 54],⟨areaIndex (1,2,3),true,(411097/1000000)⟩⟩, .regular ⟨.polynomial 62,[7, 22, 205],⟨areaIndex (1,2,8),true,(366779/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[221, 18, 11],⟨areaIndex (1,5,7),true,(94291/250000)⟩⟩, .regular ⟨.polynomial 4,[249, 37, 248, 242, 188],⟨areaIndex (0,1,4),true,(72603/500000)⟩⟩,
   .regular ⟨.polynomial 67,[7, 38, 6, 243, 189],⟨areaIndex (0,2,4),true,(470407/1000000)⟩⟩, .regular ⟨.polynomial 67,[193, 190, 8, 39, 244],⟨areaIndex (0,2,5),false,(514879/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,5),false,(514879/1000000)⟩, ⟨areaIndex (0,2,4),true,(470407/1000000)⟩, ⟨areaIndex (0,1,4),true,(72603/500000)⟩,
   ⟨areaIndex (1,5,7),true,(94291/250000)⟩, ⟨areaIndex (1,2,8),true,(366779/1000000)⟩, ⟨areaIndex (1,2,3),true,(411097/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(443361/1000000)⟩, ⟨areaIndex (0,2,8),true,(227337/500000)⟩, ⟨areaIndex (0,2,5),true,(388747/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(271893/500000)⟩, ⟨areaIndex (2,8,9),true,(3347/25000)⟩, ⟨areaIndex (0,4,7),false,(114351/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 97,[191, 11, 79, 40, 245],⟨areaIndex (0,5,7),false,(223973/500000)⟩⟩, .regular ⟨.polynomial 69,[246, 238, 7, 41, 190],⟨areaIndex (0,3,5),true,(709/1000)⟩⟩,
   .regular ⟨.polynomial 69,[247, 239, 8, 42, 193],⟨areaIndex (0,4,9),true,(367261/500000)⟩⟩, .regular ⟨.polynomial 70,[248, 237, 82, 0, 14],⟨areaIndex (0,3,9),true,(93261/200000)⟩⟩,
   .regular ⟨.polynomial 71,[28, 241, 0, 27, 195],⟨areaIndex (0,6,9),true,(210021/1000000)⟩⟩, .regular ⟨.polynomial 7,[45, 0, 244, 242, 194],⟨areaIndex (0,5,6),true,(124023/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[0, 240, 243, 27, 5],⟨areaIndex (0,6,9),true,(211831/1000000)⟩⟩, .regular ⟨.polynomial 99,[46, 217, 11, 68, 33],⟨areaIndex (1,2,7),true,(74999/500000)⟩⟩,
   .regular ⟨.polynomial 10,[260, 53, 253, 13, 192],⟨areaIndex (0,2,3),true,(552257/1000000)⟩⟩, .regular ⟨.polynomial 11,[261, 59, 254, 236, 193],⟨areaIndex (0,3,7),true,(6747/31250)⟩⟩,
   .regular ⟨.polynomial 13,[1, 135, 8, 55, 202],⟨areaIndex (2,3,5),true,(198729/250000)⟩⟩, .regular ⟨.polynomial 14,[2, 124, 253, 56, 203],⟨areaIndex (2,3,8),true,(8569/50000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(8569/50000)⟩, ⟨areaIndex (2,3,5),true,(198729/250000)⟩, ⟨areaIndex (0,3,7),true,(6747/31250)⟩,
   ⟨areaIndex (0,2,3),true,(552257/1000000)⟩, ⟨areaIndex (1,2,7),true,(74999/500000)⟩, ⟨areaIndex (0,6,9),true,(211831/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(124023/1000000)⟩, ⟨areaIndex (0,6,9),true,(210021/1000000)⟩, ⟨areaIndex (0,3,9),true,(93261/200000)⟩,
   ⟨areaIndex (0,4,9),true,(367261/500000)⟩, ⟨areaIndex (0,3,5),true,(709/1000)⟩, ⟨areaIndex (0,5,7),false,(223973/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 72,[254, 61, 8, 125, 204],⟨areaIndex (3,8,9),true,(27479/250000)⟩⟩, .regular ⟨.polynomial 73,[14, 138, 53, 58, 205],⟨areaIndex (2,4,5),true,(4513/20000)⟩⟩,
   .regular ⟨.polynomial 75,[54, 63, 11, 139, 206],⟨areaIndex (4,5,9),true,(190849/1000000)⟩⟩, .regular ⟨.polynomial 100,[232, 257, 225, 260, 59, 5, 69],⟨areaIndex (4,7,8),true,(115171/500000)⟩⟩,
   .regular ⟨.polynomial 79,[21, 10, 5, 266, 55, 40, 199],⟨areaIndex (0,2,6),true,(45709/250000)⟩⟩, .regular ⟨.polynomial 32,[72, 269, 251, 246, 14, 244, 28],⟨areaIndex (1,3,9),true,(94223/250000)⟩⟩,
   .regular ⟨.polynomial 37,[270, 235, 263, 10, 20, 78, 202],⟨areaIndex (0,2,7),true,(35229/200000)⟩⟩, .regular ⟨.polynomial 38,[144, 0, 59, 79, 17, 236, 211],⟨areaIndex (2,5,7),true,(15919/100000)⟩⟩,
   .regular ⟨.polynomial 39,[265, 230, 133, 1, 262, 237, 48],⟨areaIndex (2,3,7),true,(177953/1000000)⟩⟩, .regular ⟨.polynomial 101,[11, 31, 255, 9, 17, 231, 53],⟨areaIndex (3,7,9),true,(151401/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[23, 226, 66, 20, 29, 147, 145],⟨areaIndex (0,4,8),true,(2717/6250)⟩⟩, .regular ⟨.polynomial 83,[148, 43, 63, 226, 21, 7, 215],⟨areaIndex (5,7,8),true,(70763/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(70763/250000)⟩, ⟨areaIndex (0,4,8),true,(2717/6250)⟩, ⟨areaIndex (3,7,9),true,(151401/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(177953/1000000)⟩, ⟨areaIndex (2,5,7),true,(15919/100000)⟩, ⟨areaIndex (0,2,7),true,(35229/200000)⟩,
   ⟨areaIndex (1,3,9),true,(94223/250000)⟩, ⟨areaIndex (0,2,6),true,(45709/250000)⟩, ⟨areaIndex (4,7,8),true,(115171/500000)⟩,
   ⟨areaIndex (4,5,9),true,(190849/1000000)⟩, ⟨areaIndex (2,4,5),true,(4513/20000)⟩, ⟨areaIndex (3,8,9),true,(27479/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 42,[269, 220, 149, 258, 64, 2, 215],⟨areaIndex (4,7,9),true,(8213/62500)⟩⟩, .regular ⟨.polynomial 84,[219, 270, 63],⟨areaIndex (0,2,3),false,(679133/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[7, 16, 5],⟨areaIndex (0,2,3),true,(285001/500000)⟩⟩, .regular ⟨.polynomial 44,[10, 21, 241],⟨areaIndex (0,2,5),true,(399859/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[9, 48, 238],⟨areaIndex (0,2,8),true,(231609/500000)⟩⟩, .regular ⟨.polynomial 87,[274, 19, 46],⟨areaIndex (0,4,7),true,(391269/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[275, 20, 41],⟨areaIndex (3,4,7),true,(181/400)⟩⟩, .regular ⟨.polynomial 88,[276, 27, 220],⟨areaIndex (3,4,9),true,(77589/200000)⟩⟩,
   .regular ⟨.polynomial 102,[30, 22, 31],⟨areaIndex (3,5,7),true,(238479/500000)⟩⟩, .regular ⟨.polynomial 47,[25, 260, 12],⟨areaIndex (1,2,3),true,(420951/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[13, 251, 3],⟨areaIndex (2,3,4),true,(723453/1000000)⟩⟩, .regular ⟨.polynomial 103,[158, 14, 15],⟨areaIndex (3,5,7),false,(545661/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(545661/1000000)⟩, ⟨areaIndex (2,3,4),true,(723453/1000000)⟩, ⟨areaIndex (1,2,3),true,(420951/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(238479/500000)⟩, ⟨areaIndex (3,4,9),true,(77589/200000)⟩, ⟨areaIndex (3,4,7),true,(181/400)⟩,
   ⟨areaIndex (0,4,7),true,(391269/1000000)⟩, ⟨areaIndex (0,2,8),true,(231609/500000)⟩, ⟨areaIndex (0,2,5),true,(399859/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(285001/500000)⟩, ⟨areaIndex (0,2,3),false,(679133/1000000)⟩, ⟨areaIndex (4,7,9),true,(8213/62500)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 50,[253, 246, 20],⟨areaIndex (2,4,8),true,(208171/500000)⟩⟩, .regular ⟨.polynomial 92,[254, 246, 12],⟨areaIndex (2,4,9),true,(9919/31250)⟩⟩,
   .regular ⟨.polynomial 93,[18, 247, 234],⟨areaIndex (2,5,9),true,(34519/100000)⟩⟩, .support 53 ⟨areaIndex (0,3,5), areaIndex (0,3,4), areaIndex (0,4,5), (897/1000)⟩ [37, 231] ⟨areaIndex (0,4,5),true,(150803/1000000)⟩,
   .regular ⟨.polynomial 55,[6],⟨areaIndex (1,2,5),true,(420951/1000000)⟩⟩, .regular ⟨.polynomial 95,[27],⟨areaIndex (2,3,4),false,(15487/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[42, 256, 36, 25, 19, 5, 241],⟨areaIndex (4,6,8),true,(232609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[43, 257, 37, 26, 40, 5, 28],⟨areaIndex (4,6,9),true,(63907/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[76, 254, 64, 25, 40, 263, 31],⟨areaIndex (3,7,9),true,(78851/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[237, 158, 22, 287, 18, 10],⟨areaIndex (2,3,8),true,(35389/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[237, 250, 60, 288, 238, 6],⟨areaIndex (0,4,8),false,(255603/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[238, 251, 61, 289, 65, 274, 50],⟨areaIndex (1,7,8),true,(132841/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(132841/1000000)⟩, ⟨areaIndex (0,4,8),false,(255603/500000)⟩, ⟨areaIndex (2,3,8),true,(35389/200000)⟩,
   ⟨areaIndex (3,7,9),true,(78851/500000)⟩, ⟨areaIndex (4,6,9),true,(63907/200000)⟩, ⟨areaIndex (4,6,8),true,(232609/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(15487/20000)⟩, ⟨areaIndex (1,2,5),true,(420951/1000000)⟩, ⟨areaIndex (0,4,5),true,(150803/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(34519/100000)⟩, ⟨areaIndex (2,4,9),true,(9919/31250)⟩, ⟨areaIndex (2,4,8),true,(208171/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[239, 252, 62, 290, 20, 171],⟨areaIndex (2,5,8),false,(306337/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,0,3, false⟩,[2, 6, 284, 288, 294, 291],⟨areaIndex (0,3,6),true,(143173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,0,5, true⟩,[239, 6, 43, 289, 10, 287],⟨areaIndex (0,5,6),true,(31231/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[238, 30, 278, 43, 301, 34, 1],⟨areaIndex (0,6,7),true,(123157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[239, 31, 279, 44, 300, 23, 294],⟨areaIndex (0,7,8),true,(201009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[11, 166, 16, 7, 27, 247],⟨areaIndex (0,2,8),false,(569519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[12, 167, 17, 8, 26, 52, 14],⟨areaIndex (0,5,8),true,(483473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[178, 22, 35, 34, 308, 307, 306],⟨areaIndex (0,1,7),true,(129207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[179, 23, 36, 35, 29, 28],⟨areaIndex (0,2,7),true,(91693/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[180, 24, 37, 36, 23, 16],⟨areaIndex (1,2,7),true,(160761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[9, 34, 268, 38, 252, 18, 11],⟨areaIndex (0,4,7),false,(455797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[23, 35, 262, 263, 278, 20, 268],⟨areaIndex (2,8,9),true,(67991/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(67991/500000)⟩, ⟨areaIndex (0,4,7),false,(455797/1000000)⟩, ⟨areaIndex (1,2,7),true,(160761/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(91693/500000)⟩, ⟨areaIndex (0,1,7),true,(129207/1000000)⟩, ⟨areaIndex (0,5,8),true,(483473/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(569519/1000000)⟩, ⟨areaIndex (0,7,8),true,(201009/1000000)⟩, ⟨areaIndex (0,6,7),true,(123157/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(31231/250000)⟩, ⟨areaIndex (0,3,6),true,(143173/1000000)⟩, ⟨areaIndex (2,5,8),false,(306337/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 57,[3, 50, 39],⟨areaIndex (0,2,3),true,(577243/1000000)⟩⟩, .regular ⟨.polynomial 58,[44, 10, 275],⟨areaIndex (0,2,5),true,(10019/25000)⟩⟩,
   .regular ⟨.polynomial 96,[5, 9, 272],⟨areaIndex (0,2,8),true,(95479/200000)⟩⟩, .regular ⟨.polynomial 59,[53, 297, 18],⟨areaIndex (0,3,9),true,(233303/500000)⟩⟩,
   .regular ⟨.polynomial 60,[6, 291, 43],⟨areaIndex (1,2,3),true,(215857/500000)⟩⟩, .regular ⟨.polynomial 62,[7, 17, 275],⟨areaIndex (1,2,8),true,(193301/500000)⟩⟩,
   .regular ⟨.polynomial 4,[318, 26, 317, 311, 257],⟨areaIndex (0,1,4),true,(73/500)⟩⟩, .regular ⟨.polynomial 67,[6, 27, 5, 312, 258],⟨areaIndex (0,2,4),true,(244913/500000)⟩⟩,
   .regular ⟨.polynomial 67,[262, 259, 7, 28, 313],⟨areaIndex (0,2,5),false,(506031/1000000)⟩⟩, .regular ⟨.polynomial 97,[260, 10, 59, 29, 314],⟨areaIndex (0,5,7),false,(442721/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[315, 307, 6, 30, 259],⟨areaIndex (0,3,5),true,(142939/200000)⟩⟩, .regular ⟨.polynomial 69,[316, 308, 7, 31, 262],⟨areaIndex (0,4,9),true,(740421/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(740421/1000000)⟩, ⟨areaIndex (0,3,5),true,(142939/200000)⟩, ⟨areaIndex (0,5,7),false,(442721/1000000)⟩,
   ⟨areaIndex (0,2,5),false,(506031/1000000)⟩, ⟨areaIndex (0,2,4),true,(244913/500000)⟩, ⟨areaIndex (0,1,4),true,(73/500)⟩,
   ⟨areaIndex (1,2,8),true,(193301/500000)⟩, ⟨areaIndex (1,2,3),true,(215857/500000)⟩, ⟨areaIndex (0,3,9),true,(233303/500000)⟩,
   ⟨areaIndex (0,2,8),true,(95479/200000)⟩, ⟨areaIndex (0,2,5),true,(10019/25000)⟩, ⟨areaIndex (0,2,3),true,(577243/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 70,[317, 306, 62, 0, 13],⟨areaIndex (0,3,9),true,(61541/125000)⟩⟩, .regular ⟨.polynomial 71,[23, 310, 0, 22, 264],⟨areaIndex (0,6,9),true,(8631/40000)⟩⟩,
   .regular ⟨.polynomial 7,[34, 0, 313, 311, 263],⟨areaIndex (0,5,6),true,(62847/500000)⟩⟩, .regular ⟨.polynomial 98,[0, 309, 312, 23, 5],⟨areaIndex (0,6,9),true,(109731/500000)⟩⟩,
   .regular ⟨.polynomial 8,[11, 62, 35, 41, 199],⟨areaIndex (1,2,4),true,(91063/200000)⟩⟩, .regular ⟨.polynomial 99,[36, 287, 11, 57, 28],⟨areaIndex (1,2,7),true,(164347/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[330, 43, 323, 13, 52],⟨areaIndex (1,3,4),true,(47133/62500)⟩⟩, .regular ⟨.polynomial 11,[331, 48, 324, 306, 263],⟨areaIndex (0,3,7),true,(111037/500000)⟩⟩,
   .regular ⟨.polynomial 14,[19, 193, 322, 45, 272],⟨areaIndex (2,3,8),true,(177983/1000000)⟩⟩, .regular ⟨.polynomial 104,[10, 50, 1, 206, 273],⟨areaIndex (3,5,7),true,(49479/100000)⟩⟩,
   .regular ⟨.polynomial 105,[15, 207, 42, 3, 274],⟨areaIndex (1,4,5),true,(11579/62500)⟩⟩, .regular ⟨.polynomial 73,[15, 208, 43, 48, 275],⟨areaIndex (2,4,5),true,(58943/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(58943/250000)⟩, ⟨areaIndex (1,4,5),true,(11579/62500)⟩, ⟨areaIndex (3,5,7),true,(49479/100000)⟩,
   ⟨areaIndex (2,3,8),true,(177983/1000000)⟩, ⟨areaIndex (0,3,7),true,(111037/500000)⟩, ⟨areaIndex (1,3,4),true,(47133/62500)⟩,
   ⟨areaIndex (1,2,7),true,(164347/1000000)⟩, ⟨areaIndex (1,2,4),true,(91063/200000)⟩, ⟨areaIndex (0,6,9),true,(109731/500000)⟩,
   ⟨areaIndex (0,5,6),true,(62847/500000)⟩, ⟨areaIndex (0,6,9),true,(8631/40000)⟩, ⟨areaIndex (0,3,9),true,(61541/125000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 106,[44, 53, 54, 209, 276],⟨areaIndex (4,5,7),true,(161557/1000000)⟩⟩, .regular ⟨.polynomial 75,[45, 53, 13, 210, 277],⟨areaIndex (4,5,9),true,(102857/500000)⟩⟩,
   .regular ⟨.polynomial 100,[303, 328, 296, 331, 49, 6, 60],⟨areaIndex (4,7,8),true,(243913/1000000)⟩⟩, .regular ⟨.polynomial 107,[270, 28, 5, 20, 314, 47, 332],⟨areaIndex (1,5,7),false,(105141/200000)⟩⟩,
   .regular ⟨.polynomial 29,[23, 327, 53, 338, 11, 38, 272],⟨areaIndex (0,2,6),true,(38823/200000)⟩⟩, .regular ⟨.polynomial 108,[49, 71, 3, 341, 326, 10, 278],⟨areaIndex (1,3,5),true,(51841/62500)⟩⟩,
   .regular ⟨.polynomial 109,[5, 309, 286, 55, 4, 69, 213],⟨areaIndex (4,7,9),true,(134699/1000000)⟩⟩, .regular ⟨.polynomial 37,[343, 308, 336, 13, 24, 70, 275],⟨areaIndex (0,2,7),true,(188201/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[217, 0, 52, 71, 21, 309, 284],⟨areaIndex (2,5,7),true,(163349/1000000)⟩⟩, .regular ⟨.polynomial 39,[338, 303, 206, 1, 335, 310, 46],⟨areaIndex (2,3,7),true,(180427/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[14, 34, 328, 13, 21, 304, 40],⟨areaIndex (3,7,9),true,(81241/500000)⟩⟩, .regular ⟨.polynomial 81,[27, 299, 58, 24, 32, 220, 218],⟨areaIndex (0,4,8),true,(452037/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(452037/1000000)⟩, ⟨areaIndex (3,7,9),true,(81241/500000)⟩, ⟨areaIndex (2,3,7),true,(180427/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(163349/1000000)⟩, ⟨areaIndex (0,2,7),true,(188201/1000000)⟩, ⟨areaIndex (4,7,9),true,(134699/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(51841/62500)⟩, ⟨areaIndex (0,2,6),true,(38823/200000)⟩, ⟨areaIndex (1,5,7),false,(105141/200000)⟩,
   ⟨areaIndex (4,7,8),true,(243913/1000000)⟩, ⟨areaIndex (4,5,9),true,(102857/500000)⟩, ⟨areaIndex (4,5,7),true,(161557/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 110,[56, 1, 10, 16, 333, 65, 285],⟨areaIndex (3,5,7),true,(62183/125000)⟩⟩, .regular ⟨.polynomial 111,[32, 12, 7, 314, 56, 66, 220],⟨areaIndex (1,4,7),true,(47769/125000)⟩⟩,
   .regular ⟨.polynomial 83,[223, 45, 58, 301, 27, 11, 290],⟨areaIndex (5,7,8),true,(15003/50000)⟩⟩, .regular ⟨.polynomial 84,[293, 344, 57],⟨areaIndex (0,2,3),false,(668173/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[8, 20, 6],⟨areaIndex (0,2,3),true,(295351/500000)⟩⟩, .regular ⟨.polynomial 44,[12, 26, 315],⟨areaIndex (0,2,5),true,(412809/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[10, 49, 312],⟨areaIndex (0,2,8),true,(48221/100000)⟩⟩, .regular ⟨.polynomial 87,[348, 23, 44],⟨areaIndex (3,4,7),true,(460277/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[349, 31, 293],⟨areaIndex (3,4,9),true,(25873/62500)⟩⟩, .regular ⟨.polynomial 102,[34, 25, 69],⟨areaIndex (0,5,7),true,(97777/250000)⟩⟩,
   .regular ⟨.polynomial 112,[333, 18, 70],⟨areaIndex (1,3,5),false,(489183/500000)⟩⟩, .regular ⟨.polynomial 91,[13, 324, 3],⟨areaIndex (2,3,4),true,(91713/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(91713/125000)⟩, ⟨areaIndex (1,3,5),false,(489183/500000)⟩, ⟨areaIndex (0,5,7),true,(97777/250000)⟩,
   ⟨areaIndex (3,4,9),true,(25873/62500)⟩, ⟨areaIndex (3,4,7),true,(460277/1000000)⟩, ⟨areaIndex (0,2,8),true,(48221/100000)⟩,
   ⟨areaIndex (0,2,5),true,(412809/1000000)⟩, ⟨areaIndex (0,2,3),true,(295351/500000)⟩, ⟨areaIndex (0,2,3),false,(668173/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(15003/50000)⟩, ⟨areaIndex (1,4,7),true,(47769/125000)⟩, ⟨areaIndex (3,5,7),true,(62183/125000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 103,[231, 14, 15],⟨areaIndex (3,5,7),false,(134757/250000)⟩⟩, .regular ⟨.polynomial 50,[326, 319, 22],⟨areaIndex (2,4,8),true,(429913/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[327, 319, 19],⟨areaIndex (2,4,9),true,(320699/1000000)⟩⟩, .regular ⟨.polynomial 113,[18, 321, 12],⟨areaIndex (2,5,8),true,(556409/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[19, 321, 308],⟨areaIndex (2,5,9),true,(349349/1000000)⟩⟩, .support 53 ⟨areaIndex (0,3,5), areaIndex (0,3,4), areaIndex (0,4,5), (897/1000)⟩ [42, 305] ⟨areaIndex (0,4,5),true,(76007/500000)⟩,
   .regular ⟨.polynomial 95,[30],⟨areaIndex (2,3,4),false,(191057/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[46, 329, 40, 26, 43, 4, 29],⟨areaIndex (4,6,9),true,(66509/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[308, 229, 20, 358, 49, 300],⟨areaIndex (1,4,8),false,(124763/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[309, 230, 21, 359, 61, 344, 19],⟨areaIndex (1,7,8),true,(68133/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[310, 231, 22, 360, 17, 10],⟨areaIndex (2,3,8),true,(181261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[310, 323, 64, 361, 311, 5],⟨areaIndex (0,4,8),false,(102211/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(102211/200000)⟩, ⟨areaIndex (2,3,8),true,(181261/1000000)⟩, ⟨areaIndex (1,7,8),true,(68133/500000)⟩,
   ⟨areaIndex (1,4,8),false,(124763/200000)⟩, ⟨areaIndex (4,6,9),true,(66509/200000)⟩, ⟨areaIndex (2,3,4),false,(191057/250000)⟩,
   ⟨areaIndex (0,4,5),true,(76007/500000)⟩, ⟨areaIndex (2,5,9),true,(349349/1000000)⟩, ⟨areaIndex (2,5,8),true,(556409/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(320699/1000000)⟩, ⟨areaIndex (2,4,8),true,(429913/1000000)⟩, ⟨areaIndex (3,5,7),false,(134757/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 6,0,5, true⟩,[309, 4, 44, 359, 6, 357],⟨areaIndex (0,5,6),true,(63379/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[308, 27, 348, 43, 369, 18, 363],⟨areaIndex (0,7,8),true,(51239/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[7, 18, 339, 28, 7],⟨areaIndex (3,4,7),false,(490801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[8, 236, 13, 4, 23, 317],⟨areaIndex (0,2,8),false,(280321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[9, 237, 14, 5, 22, 53, 10],⟨areaIndex (0,5,8),true,(503079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[248, 28, 32, 31, 24, 23],⟨areaIndex (0,2,7),true,(193669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[249, 330, 14, 7, 249],⟨areaIndex (2,5,8),false,(608543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[250, 331, 15, 8, 19, 252],⟨areaIndex (3,4,8),true,(25339/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,3, false⟩,[1, 29, 338, 35, 28, 57, 370],⟨areaIndex (0,3,7),false,(252519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[2, 30, 339, 36, 323, 15, 9],⟨areaIndex (0,4,7),false,(56769/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,4, false⟩,[3, 31, 340, 37, 316, 47, 13],⟨areaIndex (1,4,7),false,(239427/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[22, 32, 334, 335, 350, 18, 340],⟨areaIndex (2,8,9),true,(34307/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(34307/250000)⟩, ⟨areaIndex (1,4,7),false,(239427/500000)⟩, ⟨areaIndex (0,4,7),false,(56769/125000)⟩,
   ⟨areaIndex (0,3,7),false,(252519/1000000)⟩, ⟨areaIndex (3,4,8),true,(25339/250000)⟩, ⟨areaIndex (2,5,8),false,(608543/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(193669/1000000)⟩, ⟨areaIndex (0,5,8),true,(503079/1000000)⟩, ⟨areaIndex (0,2,8),false,(280321/500000)⟩,
   ⟨areaIndex (3,4,7),false,(490801/1000000)⟩, ⟨areaIndex (0,7,8),true,(51239/250000)⟩, ⟨areaIndex (0,5,6),true,(63379/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 57,[6, 52, 38],⟨areaIndex (0,2,3),true,(59617/100000)⟩⟩, .regular ⟨.polynomial 58,[44, 12, 347],⟨areaIndex (0,2,5),true,(413873/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[8, 12, 344],⟨areaIndex (0,2,8),true,(3933/8000)⟩⟩, .regular ⟨.polynomial 4,[387, 21, 386, 380, 326],⟨areaIndex (0,1,4),true,(146477/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[3, 22, 2, 381, 327],⟨areaIndex (0,2,4),true,(50683/100000)⟩⟩, .regular ⟨.polynomial 69,[382, 374, 64, 23, 326],⟨areaIndex (0,3,5),true,(720489/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[383, 375, 65, 24, 329],⟨areaIndex (0,4,9),true,(93303/125000)⟩⟩, .regular ⟨.polynomial 70,[384, 373, 59, 0, 9],⟨areaIndex (0,3,9),true,(253553/500000)⟩⟩,
   .regular ⟨.polynomial 11,[392, 36, 385, 367, 324],⟨areaIndex (0,3,7),true,(224643/1000000)⟩⟩, .regular ⟨.polynomial 14,[8, 13, 383, 33, 333],⟨areaIndex (2,3,8),true,(182183/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[4, 38, 1, 267, 334],⟨areaIndex (3,5,7),true,(506863/1000000)⟩⟩, .regular ⟨.polynomial 114,[35, 347, 1, 268, 266],⟨areaIndex (3,4,8),true,(50739/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(50739/500000)⟩, ⟨areaIndex (3,5,7),true,(506863/1000000)⟩, ⟨areaIndex (2,3,8),true,(182183/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(224643/1000000)⟩, ⟨areaIndex (0,3,9),true,(253553/500000)⟩, ⟨areaIndex (0,4,9),true,(93303/125000)⟩,
   ⟨areaIndex (0,3,5),true,(720489/1000000)⟩, ⟨areaIndex (0,2,4),true,(50683/100000)⟩, ⟨areaIndex (0,1,4),true,(146477/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(3933/8000)⟩, ⟨areaIndex (0,2,5),true,(413873/1000000)⟩, ⟨areaIndex (0,2,3),true,(59617/100000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 73,[7, 269, 30, 36, 336],⟨areaIndex (2,4,5),true,(242041/1000000)⟩⟩, .regular ⟨.polynomial 75,[31, 40, 6, 270, 337],⟨areaIndex (4,5,9),true,(212977/1000000)⟩⟩,
   .regular ⟨.polynomial 115,[5, 53, 40, 52, 37],⟨areaIndex (0,2,7),true,(19899/100000)⟩⟩, .regular ⟨.polynomial 100,[364, 389, 357, 392, 37, 6, 47],⟨areaIndex (4,7,8),true,(254077/1000000)⟩⟩,
   .regular ⟨.polynomial 107,[41, 18, 5, 12, 375, 34, 393],⟨areaIndex (1,5,7),false,(512891/1000000)⟩⟩, .regular ⟨.polynomial 38,[274, 2, 35, 55, 11, 366, 341],⟨areaIndex (2,5,7),true,(8337/50000)⟩⟩,
   .regular ⟨.polynomial 39,[395, 360, 6, 3, 392, 367, 30],⟨areaIndex (2,3,7),true,(22841/125000)⟩⟩, .regular ⟨.polynomial 101,[10, 19, 385, 9, 11, 361, 27],⟨areaIndex (3,7,9),true,(6773/40000)⟩⟩,
   .regular ⟨.polynomial 81,[15, 356, 42, 14, 17, 277, 275],⟨areaIndex (0,4,8),true,(18781/40000)⟩⟩, .regular ⟨.polynomial 110,[39, 1, 7, 12, 390, 49, 342],⟨areaIndex (3,5,7),true,(508851/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[406, 6, 399, 36, 18, 357, 338],⟨areaIndex (0,7,8),true,(51401/250000)⟩⟩, .regular ⟨.polynomial 83,[280, 0, 41, 358, 17, 7, 347],⟨areaIndex (5,7,8),true,(313353/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(313353/1000000)⟩, ⟨areaIndex (0,7,8),true,(51401/250000)⟩, ⟨areaIndex (3,5,7),true,(508851/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(18781/40000)⟩, ⟨areaIndex (3,7,9),true,(6773/40000)⟩, ⟨areaIndex (2,3,7),true,(22841/125000)⟩,
   ⟨areaIndex (2,5,7),true,(8337/50000)⟩, ⟨areaIndex (1,5,7),false,(512891/1000000)⟩, ⟨areaIndex (4,7,8),true,(254077/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(19899/100000)⟩, ⟨areaIndex (4,5,9),true,(212977/1000000)⟩, ⟨areaIndex (2,4,5),true,(242041/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 116,[408, 27, 383],⟨areaIndex (0,1,7),true,(2098/15625)⟩⟩, .regular ⟨.polynomial 84,[351, 402, 42],⟨areaIndex (0,2,3),false,(658051/1000000)⟩⟩,
   .regular ⟨.polynomial 117,[25, 20, 281],⟨areaIndex (0,2,5),true,(86771/200000)⟩⟩, .regular ⟨.polynomial 85,[12, 18, 8],⟨areaIndex (0,2,3),true,(606361/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[405, 19, 37],⟨areaIndex (0,4,7),true,(213921/500000)⟩⟩, .regular ⟨.polynomial 87,[406, 20, 31],⟨areaIndex (3,4,7),true,(464491/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[407, 22, 351],⟨areaIndex (3,4,9),true,(214373/500000)⟩⟩, .regular ⟨.polynomial 102,[25, 22, 54],⟨areaIndex (0,5,7),true,(50763/125000)⟩⟩,
   .regular ⟨.polynomial 118,[391, 33, 41],⟨areaIndex (1,3,4),false,(175331/200000)⟩⟩, .regular ⟨.polynomial 112,[392, 16, 56],⟨areaIndex (1,3,5),false,(958919/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[15, 383, 4],⟨areaIndex (2,3,4),true,(740219/1000000)⟩⟩, .regular ⟨.polynomial 50,[384, 377, 19],⟨areaIndex (2,4,8),true,(440077/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(440077/1000000)⟩, ⟨areaIndex (2,3,4),true,(740219/1000000)⟩, ⟨areaIndex (1,3,5),false,(958919/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(175331/200000)⟩, ⟨areaIndex (0,5,7),true,(50763/125000)⟩, ⟨areaIndex (3,4,9),true,(214373/500000)⟩,
   ⟨areaIndex (3,4,7),true,(464491/1000000)⟩, ⟨areaIndex (0,4,7),true,(213921/500000)⟩, ⟨areaIndex (0,2,3),true,(606361/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(86771/200000)⟩, ⟨areaIndex (0,2,3),false,(658051/1000000)⟩, ⟨areaIndex (0,1,7),true,(2098/15625)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 113,[18, 378, 12],⟨areaIndex (2,5,8),true,(573093/1000000)⟩⟩, .support 53 ⟨areaIndex (0,3,5), areaIndex (0,3,4), areaIndex (0,4,5), (897/1000)⟩ [31, 361] ⟨areaIndex (0,4,5),true,(153247/1000000)⟩,
   .regular ⟨.polynomial 95,[3],⟨areaIndex (2,4,5),false,(259781/1000000)⟩⟩, .regular ⟨.polynomial 95,[26],⟨areaIndex (2,3,4),false,(757959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[364, 28, 19, 414, 12, 5],⟨areaIndex (2,3,8),true,(184609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[364, 377, 48, 415, 365, 3],⟨areaIndex (0,4,8),false,(510901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[297, 20, 24, 23, 14, 15],⟨areaIndex (0,2,7),true,(25541/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[298, 379, 6, 2, 3, 30],⟨areaIndex (2,4,8),false,(93799/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[299, 380, 7, 3, 299],⟨areaIndex (2,5,8),false,(121039/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[300, 381, 8, 4, 10, 302],⟨areaIndex (3,4,8),true,(51243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[301, 382, 9, 5, 33, 303],⟨areaIndex (4,5,8),true,(50789/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[3, 31, 389, 396, 12, 6],⟨areaIndex (2,3,7),true,(18339/100000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(18339/100000)⟩, ⟨areaIndex (4,5,8),true,(50789/500000)⟩, ⟨areaIndex (3,4,8),true,(51243/500000)⟩,
   ⟨areaIndex (2,5,8),false,(121039/200000)⟩, ⟨areaIndex (2,4,8),false,(93799/200000)⟩, ⟨areaIndex (0,2,7),true,(25541/125000)⟩,
   ⟨areaIndex (0,4,8),false,(510901/1000000)⟩, ⟨areaIndex (2,3,8),true,(184609/1000000)⟩, ⟨areaIndex (2,3,4),false,(757959/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(259781/1000000)⟩, ⟨areaIndex (0,4,5),true,(153247/1000000)⟩, ⟨areaIndex (2,5,8),true,(573093/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,5,8, false⟩,[4, 32, 390, 397, 3, 1],⟨areaIndex (5,7,8),false,(345037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,3, false⟩,[4, 25, 391, 31, 23, 43, 423],⟨areaIndex (0,3,7),false,(239287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[5, 26, 392, 32, 376, 12, 8],⟨areaIndex (0,4,7),false,(1811/4000)⟩⟩, .regular ⟨.polynomial 57,[8, 42, 3],⟨areaIndex (0,2,3),true,(612361/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[376, 426, 6],⟨areaIndex (0,4,8),false,(510723/1000000)⟩⟩, .regular ⟨.polynomial 119,[5, 402, 23],⟨areaIndex (2,3,4),true,(740881/1000000)⟩⟩,
   .regular ⟨.polynomial 119,[14, 6, 403],⟨areaIndex (3,4,7),false,(481569/1000000)⟩⟩, .regular ⟨.polynomial 120,[310, 7, 37],⟨areaIndex (3,5,7),false,(266337/500000)⟩⟩,
   .regular ⟨.polynomial 4,[440, 18, 439, 433, 379],⟨areaIndex (0,1,4),true,(146963/1000000)⟩⟩, .regular ⟨.polynomial 69,[434, 426, 49, 19, 378],⟨areaIndex (0,3,5),true,(724207/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[435, 427, 50, 20, 381],⟨areaIndex (0,4,9),true,(187569/250000)⟩⟩, .regular ⟨.polynomial 70,[436, 425, 50, 0, 8],⟨areaIndex (0,3,9),true,(514823/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(514823/1000000)⟩, ⟨areaIndex (0,4,9),true,(187569/250000)⟩, ⟨areaIndex (0,3,5),true,(724207/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(146963/1000000)⟩, ⟨areaIndex (3,5,7),false,(266337/500000)⟩, ⟨areaIndex (3,4,7),false,(481569/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(740881/1000000)⟩, ⟨areaIndex (0,4,8),false,(510723/1000000)⟩, ⟨areaIndex (0,2,3),true,(612361/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(1811/4000)⟩, ⟨areaIndex (0,3,7),false,(239287/1000000)⟩, ⟨areaIndex (5,7,8),false,(345037/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 121,[8, 47, 33, 6, 315],⟨areaIndex (0,2,4),true,(531999/1000000)⟩⟩, .regular ⟨.polynomial 9,[7, 403, 20, 410, 17],⟨areaIndex (2,3,7),true,(183521/1000000)⟩⟩,
   .regular ⟨.polynomial 122,[446, 0, 10, 421, 12],⟨areaIndex (1,2,3),true,(463319/1000000)⟩⟩, .regular ⟨.polynomial 11,[447, 33, 440, 422, 30],⟨areaIndex (0,3,7),true,(114643/500000)⟩⟩,
   .regular ⟨.polynomial 11,[448, 34, 441, 423, 14],⟨areaIndex (1,3,4),true,(840017/1000000)⟩⟩, .regular ⟨.polynomial 12,[449, 19, 439, 0, 389],⟨areaIndex (1,3,8),true,(19157/125000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 323, 8, 12, 390],⟨areaIndex (2,3,5),true,(107673/125000)⟩⟩, .regular ⟨.polynomial 123,[444, 5, 3, 13, 12],⟨areaIndex (0,2,3),true,(308613/500000)⟩⟩,
   .regular ⟨.polynomial 14,[0, 22, 442, 14, 392],⟨areaIndex (2,3,8),true,(93569/500000)⟩⟩, .regular ⟨.polynomial 124,[11, 7, 5, 2, 13],⟨areaIndex (0,2,3),true,(310143/500000)⟩⟩,
   .regular ⟨.polynomial 125,[6, 421, 10, 8, 44],⟨areaIndex (3,7,9),true,(8799/50000)⟩⟩, .regular ⟨.polynomial 104,[13, 41, 7, 328, 395],⟨areaIndex (3,5,7),true,(514379/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(514379/1000000)⟩, ⟨areaIndex (3,7,9),true,(8799/50000)⟩, ⟨areaIndex (0,2,3),true,(310143/500000)⟩,
   ⟨areaIndex (2,3,8),true,(93569/500000)⟩, ⟨areaIndex (0,2,3),true,(308613/500000)⟩, ⟨areaIndex (2,3,5),true,(107673/125000)⟩,
   ⟨areaIndex (1,3,8),true,(19157/125000)⟩, ⟨areaIndex (1,3,4),true,(840017/1000000)⟩, ⟨areaIndex (0,3,7),true,(114643/500000)⟩,
   ⟨areaIndex (1,2,3),true,(463319/1000000)⟩, ⟨areaIndex (2,3,7),true,(183521/1000000)⟩, ⟨areaIndex (0,2,4),true,(531999/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 126,[8, 26, 446, 42, 396],⟨areaIndex (3,7,8),true,(47221/500000)⟩⟩, .regular ⟨.polynomial 114,[19, 409, 4, 330, 328],⟨areaIndex (3,4,8),true,(25723/250000)⟩⟩,
   .regular ⟨.polynomial 73,[13, 331, 36, 20, 398],⟨areaIndex (2,4,5),true,(7783/31250)⟩⟩, .regular ⟨.polynomial 73,[399, 36, 14, 332, 21],⟨areaIndex (0,4,5),false,(16347/100000)⟩⟩,
   .regular ⟨.polynomial 106,[38, 46, 47, 333, 400],⟨areaIndex (4,5,7),true,(34359/200000)⟩⟩, .regular ⟨.polynomial 75,[39, 46, 18, 334, 401],⟨areaIndex (4,5,9),true,(108773/500000)⟩⟩,
   .regular ⟨.polynomial 127,[3, 414, 41, 335, 333],⟨areaIndex (4,5,8),true,(102317/1000000)⟩⟩, .regular ⟨.polynomial 128,[54, 8, 445, 438, 29],⟨areaIndex (1,7,9),true,(134893/1000000)⟩⟩,
   .regular ⟨.polynomial 115,[16, 62, 48, 18, 24],⟨areaIndex (0,2,7),true,(105843/500000)⟩⟩, .regular ⟨.polynomial 129,[63, 8, 423, 9, 32],⟨areaIndex (2,3,7),true,(184283/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[7, 456, 3, 12, 46, 24, 406],⟨areaIndex (2,5,8),true,(286979/500000)⟩⟩, .regular ⟨.polynomial 130,[65, 457, 425, 25, 0, 19, 34],⟨areaIndex (0,2,3),true,(38847/62500)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(38847/62500)⟩, ⟨areaIndex (2,5,8),true,(286979/500000)⟩, ⟨areaIndex (2,3,7),true,(184283/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(105843/500000)⟩, ⟨areaIndex (1,7,9),true,(134893/1000000)⟩, ⟨areaIndex (4,5,8),true,(102317/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(108773/500000)⟩, ⟨areaIndex (4,5,7),true,(34359/200000)⟩, ⟨areaIndex (0,4,5),false,(16347/100000)⟩,
   ⟨areaIndex (2,4,5),true,(7783/31250)⟩, ⟨areaIndex (3,4,8),true,(25723/250000)⟩, ⟨areaIndex (3,7,8),true,(47221/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 77,[50, 410, 21, 46, 17, 27, 461],⟨areaIndex (1,2,5),false,(263747/500000)⟩⟩, .regular ⟨.polynomial 131,[444, 26, 14, 28, 5, 462, 34],⟨areaIndex (1,3,9),true,(418009/1000000)⟩⟩,
   .regular ⟨.polynomial 132,[341, 35, 343, 5, 11, 22, 32],⟨areaIndex (0,5,7),false,(107229/250000)⟩⟩, .regular ⟨.polynomial 108,[49, 1, 9, 471, 456, 22, 408],⟨areaIndex (1,3,5),true,(920483/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[70, 22, 430, 0, 5, 447, 39],⟨areaIndex (1,2,3),true,(476867/1000000)⟩⟩, .regular ⟨.polynomial 38,[346, 8, 51, 7, 31, 438, 413],⟨areaIndex (2,5,7),true,(21311/125000)⟩⟩,
   .regular ⟨.polynomial 39,[467, 432, 16, 9, 464, 439, 37],⟨areaIndex (2,3,7),true,(37191/200000)⟩⟩, .regular ⟨.polynomial 133,[6, 41, 64, 450, 474, 0, 19],⟨areaIndex (0,1,2),false,(133327/1000000)⟩⟩,
   .regular ⟨.polynomial 134,[347, 41, 8, 15, 34, 441, 62],⟨areaIndex (0,2,5),false,(97121/200000)⟩⟩, .regular ⟨.polynomial 135,[1, 477, 4],⟨areaIndex (0,2,3),true,(637331/1000000)⟩⟩,
   .regular ⟨.polynomial 117,[0, 1, 349],⟨areaIndex (0,3,5),false,(365539/500000)⟩⟩, .regular ⟨.polynomial 102,[37, 31, 8],⟨areaIndex (3,5,7),true,(524577/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(524577/1000000)⟩, ⟨areaIndex (0,3,5),false,(365539/500000)⟩, ⟨areaIndex (0,2,3),true,(637331/1000000)⟩,
   ⟨areaIndex (0,2,5),false,(97121/200000)⟩, ⟨areaIndex (0,1,2),false,(133327/1000000)⟩, ⟨areaIndex (2,3,7),true,(37191/200000)⟩,
   ⟨areaIndex (2,5,7),true,(21311/125000)⟩, ⟨areaIndex (1,2,3),true,(476867/1000000)⟩, ⟨areaIndex (1,3,5),true,(920483/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(107229/250000)⟩, ⟨areaIndex (1,3,9),true,(418009/1000000)⟩, ⟨areaIndex (1,2,5),false,(263747/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 103,[5, 6, 0],⟨areaIndex (2,3,5),true,(44051/50000)⟩⟩, .support 53 ⟨areaIndex (0,3,5), areaIndex (0,3,4), areaIndex (0,4,5), (897/1000)⟩ [39, 21] ⟨areaIndex (0,3,4),true,(347263/500000)⟩,
   .support 54 ⟨areaIndex (0,3,4), areaIndex (0,3,5), areaIndex (3,4,5), (897/1000)⟩ [0, 3] ⟨areaIndex (3,4,5),true,(128469/1000000)⟩, .regular ⟨.polynomial 56,[0],⟨areaIndex (2,3,5),false,(871531/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(871531/1000000)⟩, ⟨areaIndex (3,4,5),true,(128469/1000000)⟩, ⟨areaIndex (0,3,4),true,(347263/500000)⟩,
   ⟨areaIndex (2,3,5),true,(44051/50000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  exact false_of_endpoints (l := 3) (u := 0)
    (index := areaIndex (2,3,5)) (low := (44051/50000))
    (high := (871531/1000000)) hb35
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhhlhStage0
