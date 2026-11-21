module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rppppmpmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppppmpmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((45003/100000),(208129/250000)), ((1691/10000),(11069/20000)), ((130847/200000),(21903/25000)), ((317391/500000),(907/1000)), ((130847/200000),(21903/25000)), ((317391/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((1691/10000),(577869/1000000)), ((26853/125000),(675727/1000000)), ((57841/125000),(784961/1000000)), ((180299/500000),(717391/1000000)), ((813741/1000000),(1)), ((156279/1000000),(125447/250000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) false, Bracket.fact (0,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (1,3,8) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (1,4,7) true,
   Bracket.fact (1,4,8) false, Bracket.fact (5,8,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(19611101209/25000000000)⟩, ⟨areaIndex (3,5,9),false,(768043087/1000000000)⟩, ⟨areaIndex (2,5,9),false,(33702613609/50000000000)⟩,
   ⟨areaIndex (2,4,9),false,(69153/200000)⟩, ⟨areaIndex (2,4,5),false,(21903/25000)⟩, ⟨areaIndex (2,3,9),false,(51914609313/200000000000)⟩,
   ⟨areaIndex (2,3,5),false,(187831229/200000000)⟩, ⟨areaIndex (1,4,5),false,(21903/25000)⟩, ⟨areaIndex (1,3,5),false,(9842737/10000000)⟩,
   ⟨areaIndex (1,3,4),false,(52294503443/100000000000)⟩, ⟨areaIndex (1,2,4),false,(35351/50000)⟩, ⟨areaIndex (0,2,9),false,(15403554173/25000000000)⟩,
   ⟨areaIndex (0,2,4),false,(21903/25000)⟩, ⟨areaIndex (0,2,3),false,(5611080763/6250000000)⟩, ⟨areaIndex (0,1,3),false,(4368695849/5000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(3097/25000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(47705496557/100000000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(279/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(88165607681/250000000000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(638919237/6250000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (19611101209/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (768043087/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (33702613609/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (69153/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (21903/25000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (51914609313/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (187831229/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (21903/25000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (9842737/10000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (52294503443/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (35351/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (15403554173/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (21903/25000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (5611080763/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (4368695849/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (3097/25000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (47705496557/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (88165607681/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (638919237/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,2,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,3,4,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨8,0,1,2,4⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 2 1 3 7 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 7 2 3 5 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 9 2 3 5 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 4 0 5 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 4 3 5 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 5 0 1 3 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 5 0 3 7 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 5 0 4 7 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 9 0 1 3 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 3 7 0 2 4 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 7 8 0 1 3 5

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 7 8 0 2 3 4

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 7 9 0 1 3 5

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,1,3,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,2,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,2,7,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (1,2,4,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,3,7,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,4,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,5,7,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (3,5,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (4,5,8,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def terms33 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((1),[(3,7,9),(1,3,7)]), ((-1023/1000),[(3,7,9)]), ((-1023/1000),[(1,3,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,3)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(4,7,8)]), ((-1),[(5,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .fan (0,1,3) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (0,3,9) 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (0,4,9) 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (1,2,4) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,3,7) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (2,5,8) 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (2,5,9) 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (3,5,9) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (3,7,9) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨0,4,5,7,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨2,3,4,5,8⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨7,0,1,3,8⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 1 3 0 2 5 7

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 1 3 0 5 7 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 2 4 0 3 7 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 2 5 1 3 7 9

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 4 8 2 3 5 9

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 5 7 0 1 2 3

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 5 9 2 3 7 8

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 7 8 2 3 4 5

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (0,1,7,8)

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (1,3,7,8)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (0,1,8) 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .fan (0,2,8) 7

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨0,3,5,7,9⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 0 3 1 2 5 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 3 7 2 4 5 8

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .affine (2,3,5,9)

def clause72 : Clause := [(relation72.index facts true).getD []]

def terms73 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause73 : Clause := [(terms73.index facts).getD []]

theorem clause73_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause73).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms73 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms73,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation74 : Relation := .plucker ⟨8,1,3,4,7⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨5,0,4,7,9⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 2 4 0 5 7 9

def clause77 : Clause := [(relation77.index facts false).getD []]

def terms78 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause78 : Clause := [(terms78.index facts).getD []]

theorem clause78_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause78).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms78 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms78,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation79 : Relation := .affine (0,3,8,9)

def clause79 : Clause := [(relation79.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   clause73_holds S hs,
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   clause78_holds S hs,
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[13, 61, 56],⟨areaIndex (2,3,7),false,(711773/1000000)⟩⟩, .regular ⟨.polynomial 1,[13, 62, 54],⟨areaIndex (2,4,7),false,(17253/25000)⟩⟩,
   .regular ⟨.polynomial 2,[14, 62, 32],⟨areaIndex (0,4,8),false,(12603/25000)⟩⟩, .regular ⟨.polynomial 3,[71, 36, 67, 47, 14],⟨areaIndex (1,2,3),true,(118789/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[72, 36, 66, 50, 16],⟨areaIndex (1,2,5),true,(103283/1000000)⟩⟩, .regular ⟨.polynomial 5,[69, 35, 65, 41, 17],⟨areaIndex (2,3,8),true,(113117/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[69, 39, 65, 42, 19],⟨areaIndex (2,4,9),true,(110389/1000000)⟩⟩, .regular ⟨.polynomial 7,[70, 36, 69, 38, 11],⟨areaIndex (0,2,7),true,(103283/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[75, 41, 63, 4, 21],⟨areaIndex (1,3,9),true,(108807/1000000)⟩⟩, .regular ⟨.polynomial 9,[48, 39, 47, 41, 19],⟨areaIndex (4,5,8),true,(77019/500000)⟩⟩,
   .regular ⟨.polynomial 10,[75, 40, 70, 48, 7],⟨areaIndex (1,2,8),true,(102939/1000000)⟩⟩, .regular ⟨.polynomial 11,[52, 70, 32, 79, 2, 3, 24],⟨areaIndex (1,7,9),true,(128123/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(128123/1000000)⟩, ⟨areaIndex (1,2,8),true,(102939/1000000)⟩, ⟨areaIndex (4,5,8),true,(77019/500000)⟩,
   ⟨areaIndex (1,3,9),true,(108807/1000000)⟩, ⟨areaIndex (0,2,7),true,(103283/1000000)⟩, ⟨areaIndex (2,4,9),true,(110389/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(113117/1000000)⟩, ⟨areaIndex (1,2,5),true,(103283/1000000)⟩, ⟨areaIndex (1,2,3),true,(118789/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(12603/25000)⟩, ⟨areaIndex (2,4,7),false,(17253/25000)⟩, ⟨areaIndex (2,3,7),false,(711773/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[47, 59, 35, 4, 45, 63, 14],⟨areaIndex (0,3,7),true,(151333/1000000)⟩⟩, .regular ⟨.polynomial 13,[48, 60, 42, 68, 47, 62, 24],⟨areaIndex (3,5,7),true,(7559/40000)⟩⟩,
   .regular ⟨.polynomial 14,[64, 7, 30, 77, 63, 44, 18],⟨areaIndex (0,8,9),true,(95257/1000000)⟩⟩, .regular ⟨.polynomial 15,[1, 45, 32, 51, 37, 47, 13],⟨areaIndex (3,5,8),true,(67841/500000)⟩⟩,
   .regular ⟨.polynomial 16,[83, 45, 57, 78, 3, 11, 22],⟨areaIndex (0,1,7),true,(56497/500000)⟩⟩, .regular ⟨.polynomial 17,[38, 79, 64, 52, 72, 46, 19],⟨areaIndex (0,3,7),true,(8637/50000)⟩⟩,
   .regular ⟨.polynomial 18,[37, 80, 65, 50, 70, 47, 20],⟨areaIndex (0,4,7),true,(182903/1000000)⟩⟩, .regular ⟨.polynomial 19,[60, 78, 1, 63, 2, 52, 33],⟨areaIndex (2,7,9),true,(59751/500000)⟩⟩,
   .regular ⟨.polynomial 20,[83, 42, 50, 2, 80, 46, 19],⟨areaIndex (0,4,8),true,(149701/1000000)⟩⟩, .regular ⟨.polynomial 21,[63, 69, 78, 58, 87, 43, 35],⟨areaIndex (5,7,8),true,(46833/500000)⟩⟩,
   .regular ⟨.polynomial 22,[58, 70, 80, 50, 85, 44, 35],⟨areaIndex (4,7,8),true,(95313/1000000)⟩⟩, .regular ⟨.polynomial 23,[65, 70, 80, 11, 89, 44, 37],⟨areaIndex (5,7,9),true,(58601/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(58601/500000)⟩, ⟨areaIndex (4,7,8),true,(95313/1000000)⟩, ⟨areaIndex (5,7,8),true,(46833/500000)⟩,
   ⟨areaIndex (0,4,8),true,(149701/1000000)⟩, ⟨areaIndex (2,7,9),true,(59751/500000)⟩, ⟨areaIndex (0,4,7),true,(182903/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(8637/50000)⟩, ⟨areaIndex (0,1,7),true,(56497/500000)⟩, ⟨areaIndex (3,5,8),true,(67841/500000)⟩,
   ⟨areaIndex (0,8,9),true,(95257/1000000)⟩, ⟨areaIndex (3,5,7),true,(7559/40000)⟩, ⟨areaIndex (0,3,7),true,(151333/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[38, 7, 6],⟨areaIndex (1,3,7),false,(294003/500000)⟩⟩, .regular ⟨.polynomial 25,[17, 73, 53],⟨areaIndex (0,2,8),true,(289283/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[18, 73, 6],⟨areaIndex (0,2,9),true,(63157/200000)⟩⟩, .regular ⟨.polynomial 27,[16, 65, 57],⟨areaIndex (1,2,4),true,(288939/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[22, 56, 50],⟨areaIndex (2,3,7),true,(299117/1000000)⟩⟩, .regular ⟨.polynomial 29,[59, 57, 6],⟨areaIndex (2,4,7),true,(281313/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[59, 58, 8],⟨areaIndex (2,5,8),true,(139833/500000)⟩⟩, .regular ⟨.polynomial 31,[15, 51, 47],⟨areaIndex (3,5,9),true,(160841/500000)⟩⟩,
   .regular ⟨.polynomial 32,[22, 50, 48],⟨areaIndex (4,5,9),true,(170019/500000)⟩⟩, .support 33 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [5, 42] ⟨areaIndex (1,2,3),true,(35309/250000)⟩,
   .support 34 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [55, 9] ⟨areaIndex (1,3,9),true,(59317/500000)⟩, .regular ⟨.polynomial 35,[1],⟨areaIndex (1,2,5),true,(35309/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(35309/250000)⟩, ⟨areaIndex (1,3,9),true,(59317/500000)⟩, ⟨areaIndex (1,2,3),true,(35309/250000)⟩,
   ⟨areaIndex (4,5,9),true,(170019/500000)⟩, ⟨areaIndex (3,5,9),true,(160841/500000)⟩, ⟨areaIndex (2,5,8),true,(139833/500000)⟩,
   ⟨areaIndex (2,4,7),true,(281313/1000000)⟩, ⟨areaIndex (2,3,7),true,(299117/1000000)⟩, ⟨areaIndex (1,2,4),true,(288939/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(63157/200000)⟩, ⟨areaIndex (0,2,8),true,(289283/1000000)⟩, ⟨areaIndex (1,3,7),false,(294003/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[63],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[51, 78, 19, 20, 10, 81, 70],⟨areaIndex (2,7,9),true,(164139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, false⟩,[50, 68, 17, 12, 102, 74],⟨areaIndex (2,3,8),true,(114571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,1,3, true⟩,[50, 1, 86, 31, 53, 5, 4],⟨areaIndex (1,3,7),false,(55419/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[51, 2, 87, 32, 97, 75, 8],⟨areaIndex (3,5,7),true,(6939/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[52, 3, 88, 33, 95, 73, 8],⟨areaIndex (4,5,7),true,(1801/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[53, 4, 89, 34, 92, 11, 58],⟨areaIndex (5,7,8),true,(4847/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[3, 65, 80, 83, 110, 25],⟨areaIndex (0,3,8),true,(145449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[4, 66, 81, 84, 86, 3],⟨areaIndex (3,5,8),true,(38431/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 4, 74, 16, 113, 112, 111],⟨areaIndex (0,1,7),true,(2416/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[9, 5, 75, 17, 9],⟨areaIndex (2,3,7),false,(36997/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,9, false⟩,[10, 6, 76, 18, 50, 71, 47],⟨areaIndex (4,7,9),false,(587079/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(587079/1000000)⟩, ⟨areaIndex (2,3,7),false,(36997/62500)⟩, ⟨areaIndex (0,1,7),true,(2416/15625)⟩,
   ⟨areaIndex (3,5,8),true,(38431/250000)⟩, ⟨areaIndex (0,3,8),true,(145449/1000000)⟩, ⟨areaIndex (5,7,8),true,(4847/40000)⟩,
   ⟨areaIndex (4,5,7),true,(1801/8000)⟩, ⟨areaIndex (3,5,7),true,(6939/31250)⟩, ⟨areaIndex (1,3,7),false,(55419/100000)⟩,
   ⟨areaIndex (2,3,8),true,(114571/1000000)⟩, ⟨areaIndex (2,7,9),true,(164139/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,7), 8,0,4, true⟩,[1, 70, 76, 9, 111, 106, 29],⟨areaIndex (0,4,8),true,(210813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[2, 71, 77, 10, 81, 76, 7],⟨areaIndex (4,5,8),true,(106497/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[54, 8, 79, 20, 62, 104],⟨areaIndex (0,4,7),false,(235973/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[55, 9, 80, 21, 55],⟨areaIndex (2,4,7),false,(111599/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[0, 29, 80, 82, 85, 76, 73],⟨areaIndex (3,8,9),true,(31/250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[53, 69, 71, 3, 34, 104, 100],⟨areaIndex (0,7,8),true,(51829/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,2, false⟩,[6, 69, 72, 31, 26, 99, 98],⟨areaIndex (1,2,8),true,(62019/500000)⟩⟩, .regular ⟨.polynomial 37,[1, 77],⟨areaIndex (0,1,3),true,(175877/250000)⟩⟩,
   .regular ⟨.polynomial 38,[2, 33],⟨areaIndex (0,2,4),true,(705821/1000000)⟩⟩, .regular ⟨.polynomial 39,[79, 14],⟨areaIndex (1,3,5),true,(28841/40000)⟩⟩,
   .regular ⟨.polynomial 40,[80, 15],⟨areaIndex (2,3,5),true,(28841/40000)⟩⟩, .regular ⟨.polynomial 41,[36, 16],⟨areaIndex (2,4,5),true,(361669/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(361669/500000)⟩, ⟨areaIndex (2,3,5),true,(28841/40000)⟩, ⟨areaIndex (1,3,5),true,(28841/40000)⟩,
   ⟨areaIndex (0,2,4),true,(705821/1000000)⟩, ⟨areaIndex (0,1,3),true,(175877/250000)⟩, ⟨areaIndex (1,2,8),true,(62019/500000)⟩,
   ⟨areaIndex (0,7,8),true,(51829/500000)⟩, ⟨areaIndex (3,8,9),true,(31/250)⟩, ⟨areaIndex (2,4,7),false,(111599/200000)⟩,
   ⟨areaIndex (0,4,7),false,(235973/500000)⟩, ⟨areaIndex (4,5,8),true,(106497/500000)⟩, ⟨areaIndex (0,4,8),true,(210813/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 42,[74, 14, 101],⟨areaIndex (0,3,7),false,(110029/250000)⟩⟩, .regular ⟨.polynomial 43,[17, 46, 8],⟨areaIndex (0,3,9),true,(182353/500000)⟩⟩,
   .regular ⟨.polynomial 44,[13, 47, 80],⟨areaIndex (0,4,9),true,(39907/100000)⟩⟩, .regular ⟨.polynomial 45,[8, 101, 93],⟨areaIndex (1,2,4),true,(155019/500000)⟩⟩,
   .regular ⟨.polynomial 46,[25, 92, 86],⟨areaIndex (2,3,7),true,(300571/1000000)⟩⟩, .regular ⟨.polynomial 47,[94, 93, 22],⟨areaIndex (2,5,8),true,(12287/40000)⟩⟩,
   .regular ⟨.polynomial 48,[95, 28, 42],⟨areaIndex (2,5,9),true,(374341/1000000)⟩⟩, .regular ⟨.polynomial 49,[22, 14, 83],⟨areaIndex (3,5,9),true,(92681/250000)⟩⟩,
   .regular ⟨.polynomial 50,[90, 15, 83],⟨areaIndex (3,7,9),true,(31/100)⟩⟩, .regular ⟨.polynomial 51,[123, 116, 6, 120, 18],⟨areaIndex (0,5,9),true,(19393/200000)⟩⟩,
   .regular ⟨.polynomial 52,[106, 4, 11, 100, 74],⟨areaIndex (2,3,8),true,(11997/100000)⟩⟩, .regular ⟨.polynomial 53,[107, 4, 104, 11, 34],⟨areaIndex (2,4,9),true,(7831/62500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(7831/62500)⟩, ⟨areaIndex (2,3,8),true,(11997/100000)⟩, ⟨areaIndex (0,5,9),true,(19393/200000)⟩,
   ⟨areaIndex (3,7,9),true,(31/100)⟩, ⟨areaIndex (3,5,9),true,(92681/250000)⟩, ⟨areaIndex (2,5,9),true,(374341/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(12287/40000)⟩, ⟨areaIndex (2,3,7),true,(300571/1000000)⟩, ⟨areaIndex (1,2,4),true,(155019/500000)⟩,
   ⟨areaIndex (0,4,9),true,(39907/100000)⟩, ⟨areaIndex (0,3,9),true,(182353/500000)⟩, ⟨areaIndex (0,3,7),false,(110029/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 54,[38, 4, 14, 105, 35],⟨areaIndex (1,3,9),true,(131659/1000000)⟩⟩, .regular ⟨.polynomial 55,[27, 95, 19, 114, 12],⟨areaIndex (1,7,8),true,(6149/62500)⟩⟩,
   .regular ⟨.polynomial 56,[136, 115, 103, 18, 125, 40, 82],⟨areaIndex (0,2,7),true,(106177/1000000)⟩⟩, .regular ⟨.polynomial 57,[126, 2, 122, 17, 5, 116, 89],⟨areaIndex (5,7,9),true,(121721/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[58, 106, 98, 19, 22, 112, 24],⟨areaIndex (0,3,8),true,(169441/1000000)⟩⟩, .regular ⟨.polynomial 14,[127, 5, 93, 20, 7, 107, 81],⟨areaIndex (0,8,9),true,(19703/200000)⟩⟩,
   .regular ⟨.polynomial 15,[37, 108, 35, 114, 100, 18, 26],⟨areaIndex (3,5,8),true,(184467/1000000)⟩⟩, .regular ⟨.polynomial 17,[10, 141, 126, 20, 17, 108, 81],⟨areaIndex (0,3,7),true,(192571/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[121, 13, 11, 44, 7, 109, 43],⟨areaIndex (1,7,9),true,(88461/500000)⟩⟩, .regular ⟨.polynomial 60,[13, 111, 14, 106, 114, 31, 44],⟨areaIndex (4,8,9),true,(19647/200000)⟩⟩,
   .regular ⟨.polynomial 61,[150, 41, 48, 133, 26, 111, 95],⟨areaIndex (1,5,7),true,(27627/250000)⟩⟩, .regular ⟨.polynomial 62,[18, 99, 105, 16, 12, 7, 84],⟨areaIndex (2,7,8),true,(1574/15625)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(1574/15625)⟩, ⟨areaIndex (1,5,7),true,(27627/250000)⟩, ⟨areaIndex (4,8,9),true,(19647/200000)⟩,
   ⟨areaIndex (1,7,9),true,(88461/500000)⟩, ⟨areaIndex (0,3,7),true,(192571/1000000)⟩, ⟨areaIndex (3,5,8),true,(184467/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(19703/200000)⟩, ⟨areaIndex (0,3,8),true,(169441/1000000)⟩, ⟨areaIndex (5,7,9),true,(121721/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(106177/1000000)⟩, ⟨areaIndex (1,7,8),true,(6149/62500)⟩, ⟨areaIndex (1,3,9),true,(131659/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 63,[120, 41, 111, 0, 24, 106, 47],⟨areaIndex (4,7,8),true,(101047/1000000)⟩⟩, .regular ⟨.polynomial 23,[27, 132, 142, 4, 151, 16, 99],⟨areaIndex (5,7,9),true,(32143/250000)⟩⟩,
   .regular ⟨.polynomial 24,[100, 40, 6],⟨areaIndex (1,3,7),false,(105309/200000)⟩⟩, .regular ⟨.polynomial 64,[41, 33, 13],⟨areaIndex (0,1,8),true,(178333/500000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 135, 50],⟨areaIndex (0,2,9),true,(90829/250000)⟩⟩, .regular ⟨.polynomial 65,[129, 15, 111],⟨areaIndex (1,3,7),true,(8887/31250)⟩⟩,
   .regular ⟨.polynomial 28,[19, 6, 112],⟨areaIndex (2,3,7),true,(156853/500000)⟩⟩, .regular ⟨.polynomial 29,[121, 7, 6],⟨areaIndex (2,4,7),true,(294783/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[121, 8, 49],⟨areaIndex (2,5,8),true,(314911/1000000)⟩⟩, .regular ⟨.polynomial 31,[14, 40, 109],⟨areaIndex (3,5,9),true,(401467/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[44, 12, 110],⟨areaIndex (4,5,9),true,(404229/1000000)⟩⟩, .support 33 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [31, 104] ⟨areaIndex (1,2,3),true,(3031/20000)⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(3031/20000)⟩, ⟨areaIndex (4,5,9),true,(404229/1000000)⟩, ⟨areaIndex (3,5,9),true,(401467/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(314911/1000000)⟩, ⟨areaIndex (2,4,7),true,(294783/1000000)⟩, ⟨areaIndex (2,3,7),true,(156853/500000)⟩,
   ⟨areaIndex (1,3,7),true,(8887/31250)⟩, ⟨areaIndex (0,2,9),true,(90829/250000)⟩, ⟨areaIndex (0,1,8),true,(178333/500000)⟩,
   ⟨areaIndex (1,3,7),false,(105309/200000)⟩, ⟨areaIndex (5,7,9),true,(32143/250000)⟩, ⟨areaIndex (4,7,8),true,(101047/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.support 34 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [27, 9] ⟨areaIndex (1,3,9),true,(3761/25000)⟩, .regular ⟨.polynomial 35,[1],⟨areaIndex (1,2,5),true,(3031/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[112, 8, 18, 52, 9, 142, 131],⟨areaIndex (2,7,9),true,(90491/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,5, false⟩,[113, 139, 22, 11, 165, 107],⟨areaIndex (1,5,8),false,(339367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[111, 1, 147, 25, 157, 41, 6],⟨areaIndex (3,5,7),true,(4819/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[112, 2, 148, 26, 155, 41, 6],⟨areaIndex (4,5,7),true,(9671/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[113, 3, 149, 27, 152, 9, 118],⟨areaIndex (5,7,8),true,(25299/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,4, false⟩,[3, 0, 29, 20, 146, 130, 128],⟨areaIndex (3,4,7),true,(7979/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[67, 3, 133, 13, 172, 48, 170],⟨areaIndex (0,1,7),true,(77799/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[68, 4, 134, 14, 68],⟨areaIndex (2,3,7),false,(11461/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[69, 5, 135, 15, 142, 110],⟨areaIndex (2,4,7),false,(270419/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,9, false⟩,[70, 6, 136, 16, 110, 131, 107],⟨areaIndex (4,7,9),false,(577937/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(577937/1000000)⟩, ⟨areaIndex (2,4,7),false,(270419/500000)⟩, ⟨areaIndex (2,3,7),false,(11461/20000)⟩,
   ⟨areaIndex (0,1,7),true,(77799/500000)⟩, ⟨areaIndex (3,4,7),true,(7979/62500)⟩, ⟨areaIndex (5,7,8),true,(25299/200000)⟩,
   ⟨areaIndex (4,5,7),true,(9671/40000)⟩, ⟨areaIndex (3,5,7),true,(4819/20000)⟩, ⟨areaIndex (1,5,8),false,(339367/500000)⟩,
   ⟨areaIndex (2,7,9),true,(90491/500000)⟩, ⟨areaIndex (1,2,5),true,(3031/20000)⟩, ⟨areaIndex (1,3,9),true,(3761/25000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[2, 130, 24, 37, 48, 135, 6],⟨areaIndex (4,5,8),true,(226443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[113, 7, 138, 17, 52, 171],⟨areaIndex (0,2,7),true,(106213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,4, false⟩,[114, 1, 17, 140, 122, 164],⟨areaIndex (0,4,8),false,(229169/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, false⟩,[115, 2, 18, 141, 147, 52],⟨areaIndex (2,3,8),true,(121063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[5, 27, 28, 142, 145, 136, 43],⟨areaIndex (3,8,9),true,(65157/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[114, 129, 0, 34, 33, 164, 160],⟨areaIndex (0,7,8),true,(3283/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[6, 129, 32, 29, 168, 165, 44],⟨areaIndex (0,5,8),true,(93693/1000000)⟩⟩, .regular ⟨.polynomial 37,[1, 137],⟨areaIndex (0,1,3),true,(352453/500000)⟩⟩,
   .regular ⟨.polynomial 38,[2, 31],⟨areaIndex (0,2,4),true,(712953/1000000)⟩⟩, .regular ⟨.polynomial 39,[139, 14],⟨areaIndex (1,3,5),true,(145269/200000)⟩⟩,
   .regular ⟨.polynomial 40,[140, 15],⟨areaIndex (2,3,5),true,(145269/200000)⟩⟩, .regular ⟨.polynomial 41,[34, 16],⟨areaIndex (2,4,5),true,(91799/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(91799/125000)⟩, ⟨areaIndex (2,3,5),true,(145269/200000)⟩, ⟨areaIndex (1,3,5),true,(145269/200000)⟩,
   ⟨areaIndex (0,2,4),true,(712953/1000000)⟩, ⟨areaIndex (0,1,3),true,(352453/500000)⟩, ⟨areaIndex (0,5,8),true,(93693/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(3283/31250)⟩, ⟨areaIndex (3,8,9),true,(65157/500000)⟩, ⟨areaIndex (2,3,8),true,(121063/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(229169/500000)⟩, ⟨areaIndex (0,2,7),true,(106213/1000000)⟩, ⟨areaIndex (4,5,8),true,(226443/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 42,[134, 15, 30],⟨areaIndex (0,3,7),false,(216879/500000)⟩⟩, .regular ⟨.polynomial 66,[16, 7, 47],⟨areaIndex (0,1,8),true,(179519/500000)⟩⟩,
   .regular ⟨.polynomial 67,[12, 8, 38],⟨areaIndex (0,2,8),true,(62401/200000)⟩⟩, .regular ⟨.polynomial 43,[46, 45, 10],⟨areaIndex (0,3,9),true,(39827/100000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 40, 146],⟨areaIndex (2,3,7),true,(314799/1000000)⟩⟩, .regular ⟨.polynomial 47,[154, 41, 22],⟨areaIndex (2,5,8),true,(320231/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[155, 27, 40],⟨areaIndex (2,5,9),true,(201277/500000)⟩⟩, .regular ⟨.polynomial 49,[48, 14, 143],⟨areaIndex (3,5,9),true,(407781/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[150, 15, 143],⟨areaIndex (3,7,9),true,(158157/500000)⟩⟩, .regular ⟨.polynomial 68,[186, 176, 5, 180, 8],⟨areaIndex (0,5,9),true,(10533/100000)⟩⟩,
   .regular ⟨.polynomial 52,[166, 4, 11, 160, 134],⟨areaIndex (2,3,8),true,(6119/50000)⟩⟩, .regular ⟨.polynomial 53,[167, 4, 164, 11, 94],⟨areaIndex (2,4,9),true,(130283/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(130283/1000000)⟩, ⟨areaIndex (2,3,8),true,(6119/50000)⟩, ⟨areaIndex (0,5,9),true,(10533/100000)⟩,
   ⟨areaIndex (3,7,9),true,(158157/500000)⟩, ⟨areaIndex (3,5,9),true,(407781/1000000)⟩, ⟨areaIndex (2,5,9),true,(201277/500000)⟩,
   ⟨areaIndex (2,5,8),true,(320231/1000000)⟩, ⟨areaIndex (2,3,7),true,(314799/1000000)⟩, ⟨areaIndex (0,3,9),true,(39827/100000)⟩,
   ⟨areaIndex (0,2,8),true,(62401/200000)⟩, ⟨areaIndex (0,1,8),true,(179519/500000)⟩, ⟨areaIndex (0,3,7),false,(216879/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 69,[198, 12, 186, 34, 139],⟨areaIndex (0,2,5),true,(47021/500000)⟩⟩, .regular ⟨.polynomial 55,[28, 155, 19, 43, 12],⟨areaIndex (1,7,8),true,(51119/500000)⟩⟩,
   .regular ⟨.polynomial 10,[12, 164, 11, 172, 23],⟨areaIndex (1,2,8),true,(136159/1000000)⟩⟩, .regular ⟨.polynomial 70,[37, 55, 164, 19, 180, 192, 148],⟨areaIndex (1,5,7),true,(57581/500000)⟩⟩,
   .regular ⟨.polynomial 56,[3, 46, 165, 20, 187, 40, 144],⟨areaIndex (0,2,7),true,(54047/500000)⟩⟩, .regular ⟨.polynomial 58,[57, 167, 159, 20, 23, 173, 30],⟨areaIndex (0,3,8),true,(44943/250000)⟩⟩,
   .regular ⟨.polynomial 14,[23, 6, 154, 21, 8, 168, 142],⟨areaIndex (0,8,9),true,(100793/1000000)⟩⟩, .regular ⟨.polynomial 15,[38, 169, 36, 175, 161, 19, 32],⟨areaIndex (3,5,8),true,(196689/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 7, 187, 21, 16, 169, 142],⟨areaIndex (0,3,7),true,(3114/15625)⟩⟩, .regular ⟨.polynomial 59,[51, 14, 12, 43, 44, 170, 104],⟨areaIndex (1,7,9),true,(3039/15625)⟩⟩,
   .regular ⟨.polynomial 71,[22, 164, 16, 38, 172, 41, 36],⟨areaIndex (4,5,8),true,(57407/250000)⟩⟩, .regular ⟨.polynomial 60,[15, 173, 16, 168, 176, 0, 106],⟨areaIndex (4,8,9),true,(106633/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(106633/1000000)⟩, ⟨areaIndex (4,5,8),true,(57407/250000)⟩, ⟨areaIndex (1,7,9),true,(3039/15625)⟩,
   ⟨areaIndex (0,3,7),true,(3114/15625)⟩, ⟨areaIndex (3,5,8),true,(196689/1000000)⟩, ⟨areaIndex (0,8,9),true,(100793/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(44943/250000)⟩, ⟨areaIndex (0,2,7),true,(54047/500000)⟩, ⟨areaIndex (1,5,7),true,(57581/500000)⟩,
   ⟨areaIndex (1,2,8),true,(136159/1000000)⟩, ⟨areaIndex (1,7,8),true,(51119/500000)⟩, ⟨areaIndex (0,2,5),true,(47021/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 62,[19, 160, 166, 17, 13, 58, 145],⟨areaIndex (2,7,8),true,(26837/250000)⟩⟩, .regular ⟨.polynomial 63,[181, 42, 172, 0, 25, 167, 108],⟨areaIndex (4,7,8),true,(20717/200000)⟩⟩,
   .regular ⟨.polynomial 23,[28, 193, 203, 4, 212, 17, 160],⟨areaIndex (5,7,9),true,(131681/1000000)⟩⟩, .regular ⟨.polynomial 24,[161, 42, 6],⟨areaIndex (1,3,7),false,(259423/500000)⟩⟩,
   .regular ⟨.polynomial 64,[43, 34, 14],⟨areaIndex (0,1,8),true,(90723/250000)⟩⟩, .regular ⟨.polynomial 26,[12, 196, 50],⟨areaIndex (0,2,9),true,(95519/250000)⟩⟩,
   .regular ⟨.polynomial 27,[15, 188, 180],⟨areaIndex (1,2,4),true,(322159/1000000)⟩⟩, .regular ⟨.polynomial 65,[191, 17, 173],⟨areaIndex (1,3,7),true,(144119/500000)⟩⟩,
   .regular ⟨.polynomial 72,[115, 157, 25],⟨areaIndex (3,5,9),false,(38201/50000)⟩⟩, .regular ⟨.polynomial 28,[22, 8, 175],⟨areaIndex (2,3,7),true,(40341/125000)⟩⟩,
   .regular ⟨.polynomial 29,[184, 9, 8],⟨areaIndex (2,4,7),true,(303933/1000000)⟩⟩, .regular ⟨.polynomial 30,[184, 10, 52],⟨areaIndex (2,5,8),true,(326843/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(326843/1000000)⟩, ⟨areaIndex (2,4,7),true,(303933/1000000)⟩, ⟨areaIndex (2,3,7),true,(40341/125000)⟩,
   ⟨areaIndex (3,5,9),false,(38201/50000)⟩, ⟨areaIndex (1,3,7),true,(144119/500000)⟩, ⟨areaIndex (1,2,4),true,(322159/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(95519/250000)⟩, ⟨areaIndex (0,1,8),true,(90723/250000)⟩, ⟨areaIndex (1,3,7),false,(259423/500000)⟩,
   ⟨areaIndex (5,7,9),true,(131681/1000000)⟩, ⟨areaIndex (4,7,8),true,(20717/200000)⟩, ⟨areaIndex (2,7,8),true,(26837/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 31,[16, 43, 172],⟨areaIndex (3,5,9),true,(420003/1000000)⟩⟩, .regular ⟨.polynomial 32,[14, 13, 173],⟨areaIndex (4,5,9),true,(429261/1000000)⟩⟩,
   .support 33 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [7, 167] ⟨areaIndex (1,2,3),true,(6299/40000)⟩, .support 34 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [30, 11] ⟨areaIndex (1,3,9),true,(31177/200000)⟩,
   .regular ⟨.polynomial 35,[1],⟨areaIndex (1,2,5),true,(6299/40000)⟩⟩, .regular ⟨.polynomial 36,[42],⟨areaIndex (3,4,5),false,(54731/200000)⟩⟩,
   .regular ⟨.polynomial 73,[42],⟨areaIndex (2,3,4),false,(33201/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[177, 11, 22, 58, 13, 207, 196],⟨areaIndex (2,7,9),true,(188363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,1,5, false⟩,[178, 204, 26, 15, 230, 172],⟨areaIndex (1,5,8),false,(83387/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[176, 1, 212, 28, 222, 46, 8],⟨areaIndex (3,5,7),true,(61491/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[177, 2, 213, 29, 220, 46, 8],⟨areaIndex (4,5,7),true,(248803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[178, 3, 214, 30, 52, 11, 183],⟨areaIndex (5,7,8),true,(128507/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(128507/1000000)⟩, ⟨areaIndex (4,5,7),true,(248803/1000000)⟩, ⟨areaIndex (3,5,7),true,(61491/250000)⟩,
   ⟨areaIndex (1,5,8),false,(83387/125000)⟩, ⟨areaIndex (2,7,9),true,(188363/1000000)⟩, ⟨areaIndex (2,3,4),false,(33201/125000)⟩,
   ⟨areaIndex (3,4,5),false,(54731/200000)⟩, ⟨areaIndex (1,2,5),true,(6299/40000)⟩, ⟨areaIndex (1,3,9),true,(31177/200000)⟩,
   ⟨areaIndex (1,2,3),true,(6299/40000)⟩, ⟨areaIndex (4,5,9),true,(429261/1000000)⟩, ⟨areaIndex (3,5,9),true,(420003/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,3,4, false⟩,[3, 0, 34, 32, 211, 195, 193],⟨areaIndex (3,4,7),true,(12883/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[132, 3, 198, 15, 237, 53, 235],⟨areaIndex (0,1,7),true,(77871/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[133, 4, 199, 16, 133],⟨areaIndex (2,3,7),false,(142009/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,9, false⟩,[134, 5, 200, 17, 174, 195, 171],⟨areaIndex (4,7,9),false,(71939/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[1, 194, 27, 41, 52, 199, 5],⟨areaIndex (4,5,8),true,(28947/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[177, 6, 202, 18, 56, 40],⟨areaIndex (0,2,7),true,(108303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[178, 7, 203, 19, 178],⟨areaIndex (2,4,7),false,(534317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,4, false⟩,[179, 2, 19, 205, 187, 229],⟨areaIndex (0,4,8),false,(223203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, false⟩,[180, 3, 20, 206, 212, 57],⟨areaIndex (2,3,8),true,(24663/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[181, 4, 21, 207, 14, 15],⟨areaIndex (3,4,8),false,(1059/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[3, 32, 33, 208, 211, 202, 49],⟨areaIndex (3,8,9),true,(32967/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[26, 195, 0, 39, 38, 230, 226],⟨areaIndex (0,7,8),true,(52969/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(52969/500000)⟩, ⟨areaIndex (3,8,9),true,(32967/250000)⟩, ⟨areaIndex (3,4,8),false,(1059/6250)⟩,
   ⟨areaIndex (2,3,8),true,(24663/200000)⟩, ⟨areaIndex (0,4,8),false,(223203/500000)⟩, ⟨areaIndex (2,4,7),false,(534317/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(108303/1000000)⟩, ⟨areaIndex (4,5,8),true,(28947/125000)⟩, ⟨areaIndex (4,7,9),false,(71939/125000)⟩,
   ⟨areaIndex (2,3,7),false,(142009/250000)⟩, ⟨areaIndex (0,1,7),true,(77871/500000)⟩, ⟨areaIndex (3,4,7),true,(12883/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[8, 195, 36, 34, 234, 231, 50],⟨areaIndex (0,5,8),true,(95219/1000000)⟩⟩, .regular ⟨.polynomial 37,[1, 203],⟨areaIndex (0,1,3),true,(176447/250000)⟩⟩,
   .regular ⟨.polynomial 38,[2, 36],⟨areaIndex (0,2,4),true,(716373/1000000)⟩⟩, .regular ⟨.polynomial 39,[205, 15],⟨areaIndex (1,3,5),true,(728357/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[206, 16],⟨areaIndex (2,3,5),true,(728357/1000000)⟩⟩, .regular ⟨.polynomial 41,[39, 17],⟨areaIndex (2,4,5),true,(369471/500000)⟩⟩,
   .regular ⟨.polynomial 42,[200, 16, 34],⟨areaIndex (0,3,7),false,(1343/3125)⟩⟩, .regular ⟨.polynomial 66,[17, 7, 53],⟨areaIndex (0,1,8),true,(181959/500000)⟩⟩,
   .regular ⟨.polynomial 67,[14, 8, 43],⟨areaIndex (0,2,8),true,(321589/1000000)⟩⟩, .regular ⟨.polynomial 43,[51, 50, 10],⟨areaIndex (0,3,9),true,(412433/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[13, 45, 212],⟨areaIndex (2,3,7),true,(323663/1000000)⟩⟩, .regular ⟨.polynomial 47,[220, 46, 23],⟨areaIndex (2,5,8),true,(65771/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(65771/200000)⟩, ⟨areaIndex (2,3,7),true,(323663/1000000)⟩, ⟨areaIndex (0,3,9),true,(412433/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(321589/1000000)⟩, ⟨areaIndex (0,1,8),true,(181959/500000)⟩, ⟨areaIndex (0,3,7),false,(1343/3125)⟩,
   ⟨areaIndex (2,4,5),true,(369471/500000)⟩, ⟨areaIndex (2,3,5),true,(728357/1000000)⟩, ⟨areaIndex (1,3,5),true,(728357/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(716373/1000000)⟩, ⟨areaIndex (0,1,3),true,(176447/250000)⟩, ⟨areaIndex (0,5,8),true,(95219/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 48,[221, 28, 45],⟨areaIndex (2,5,9),true,(103261/250000)⟩⟩, .regular ⟨.polynomial 49,[53, 14, 209],⟨areaIndex (3,5,9),true,(421557/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[216, 15, 209],⟨areaIndex (3,7,9),true,(79467/250000)⟩⟩, .regular ⟨.polynomial 68,[252, 242, 5, 246, 8],⟨areaIndex (0,5,9),true,(7/64)⟩⟩,
   .regular ⟨.polynomial 52,[232, 4, 11, 226, 200],⟨areaIndex (2,3,8),true,(123813/1000000)⟩⟩, .regular ⟨.polynomial 53,[233, 4, 230, 11, 160],⟨areaIndex (2,4,9),true,(66091/500000)⟩⟩,
   .regular ⟨.polynomial 69,[264, 12, 252, 37, 205],⟨areaIndex (0,2,5),true,(47577/500000)⟩⟩, .regular ⟨.polynomial 10,[11, 229, 10, 237, 23],⟨areaIndex (1,2,8),true,(35703/250000)⟩⟩,
   .regular ⟨.polynomial 74,[240, 54, 238, 222, 22],⟨areaIndex (1,7,8),true,(53949/500000)⟩⟩, .regular ⟨.polynomial 70,[40, 60, 230, 19, 246, 258, 214],⟨areaIndex (1,5,7),true,(117703/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[3, 50, 231, 20, 253, 43, 210],⟨areaIndex (0,2,7),true,(109431/1000000)⟩⟩, .regular ⟨.polynomial 58,[62, 233, 225, 20, 23, 239, 28],⟨areaIndex (0,3,8),true,(183937/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(183937/1000000)⟩, ⟨areaIndex (0,2,7),true,(109431/1000000)⟩, ⟨areaIndex (1,5,7),true,(117703/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(53949/500000)⟩, ⟨areaIndex (1,2,8),true,(35703/250000)⟩, ⟨areaIndex (0,2,5),true,(47577/500000)⟩,
   ⟨areaIndex (2,4,9),true,(66091/500000)⟩, ⟨areaIndex (2,3,8),true,(123813/1000000)⟩, ⟨areaIndex (0,5,9),true,(7/64)⟩,
   ⟨areaIndex (3,7,9),true,(79467/250000)⟩, ⟨areaIndex (3,5,9),true,(421557/1000000)⟩, ⟨areaIndex (2,5,9),true,(103261/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 14,[23, 6, 220, 21, 8, 234, 208],⟨areaIndex (0,8,9),true,(51009/500000)⟩⟩, .regular ⟨.polynomial 15,[39, 235, 37, 241, 227, 19, 30],⟨areaIndex (3,5,8),true,(10061/50000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 7, 253, 21, 16, 235, 208],⟨areaIndex (0,3,7),true,(202269/1000000)⟩⟩, .regular ⟨.polynomial 59,[55, 14, 12, 46, 47, 236, 170],⟨areaIndex (1,7,9),true,(101217/500000)⟩⟩,
   .regular ⟨.polynomial 71,[22, 230, 16, 39, 238, 42, 37],⟨areaIndex (4,5,8),true,(117917/500000)⟩⟩, .regular ⟨.polynomial 60,[15, 239, 16, 234, 242, 0, 172],⟨areaIndex (4,8,9),true,(109757/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[19, 226, 232, 17, 13, 63, 57],⟨areaIndex (2,7,8),true,(55507/500000)⟩⟩, .regular ⟨.polynomial 63,[247, 43, 238, 0, 25, 233, 174],⟨areaIndex (4,7,8),true,(52351/500000)⟩⟩,
   .regular ⟨.polynomial 23,[28, 259, 269, 4, 278, 17, 226],⟨areaIndex (5,7,9),true,(66453/500000)⟩⟩, .regular ⟨.polynomial 24,[227, 43, 6],⟨areaIndex (1,3,7),false,(515729/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[44, 34, 13],⟨areaIndex (0,1,8),true,(184789/500000)⟩⟩, .regular ⟨.polynomial 26,[12, 262, 51],⟨areaIndex (0,2,9),true,(195397/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(195397/500000)⟩, ⟨areaIndex (0,1,8),true,(184789/500000)⟩, ⟨areaIndex (1,3,7),false,(515729/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(66453/500000)⟩, ⟨areaIndex (4,7,8),true,(52351/500000)⟩, ⟨areaIndex (2,7,8),true,(55507/500000)⟩,
   ⟨areaIndex (4,8,9),true,(109757/1000000)⟩, ⟨areaIndex (4,5,8),true,(117917/500000)⟩, ⟨areaIndex (1,7,9),true,(101217/500000)⟩,
   ⟨areaIndex (0,3,7),true,(202269/1000000)⟩, ⟨areaIndex (3,5,8),true,(10061/50000)⟩, ⟨areaIndex (0,8,9),true,(51009/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 27,[16, 254, 246],⟨areaIndex (1,2,4),true,(82203/250000)⟩⟩, .regular ⟨.polynomial 65,[257, 16, 239],⟨areaIndex (1,3,7),true,(146949/500000)⟩⟩,
   .regular ⟨.polynomial 72,[181, 223, 25],⟨areaIndex (3,5,9),false,(75353/100000)⟩⟩, .regular ⟨.polynomial 28,[22, 8, 241],⟨areaIndex (2,3,7),true,(327827/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[250, 9, 8],⟨areaIndex (2,4,7),true,(77179/250000)⟩⟩, .regular ⟨.polynomial 30,[250, 10, 53],⟨areaIndex (2,5,8),true,(332521/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 43, 238],⟨areaIndex (3,5,9),true,(53261/125000)⟩⟩, .regular ⟨.polynomial 32,[14, 13, 239],⟨areaIndex (4,5,9),true,(438591/1000000)⟩⟩,
   .support 33 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [7, 233] ⟨areaIndex (1,2,3),true,(160727/1000000)⟩, .support 34 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [30, 11] ⟨areaIndex (1,3,9),true,(157619/1000000)⟩,
   .regular ⟨.polynomial 35,[1],⟨areaIndex (1,2,5),true,(160727/1000000)⟩⟩, .regular ⟨.polynomial 36,[42],⟨areaIndex (3,4,5),false,(271643/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(271643/1000000)⟩, ⟨areaIndex (1,2,5),true,(160727/1000000)⟩, ⟨areaIndex (1,3,9),true,(157619/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(160727/1000000)⟩, ⟨areaIndex (4,5,9),true,(438591/1000000)⟩, ⟨areaIndex (3,5,9),true,(53261/125000)⟩,
   ⟨areaIndex (2,5,8),true,(332521/1000000)⟩, ⟨areaIndex (2,4,7),true,(77179/250000)⟩, ⟨areaIndex (2,3,7),true,(327827/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(75353/100000)⟩, ⟨areaIndex (1,3,7),true,(146949/500000)⟩, ⟨areaIndex (1,2,4),true,(82203/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 73,[42],⟨areaIndex (2,3,4),false,(130529/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[243, 11, 22, 59, 13, 273, 262],⟨areaIndex (2,7,9),true,(12073/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,1,5, false⟩,[244, 270, 26, 15, 296, 238],⟨areaIndex (1,5,8),false,(165601/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[242, 1, 278, 28, 288, 46, 8],⟨areaIndex (3,5,7),true,(124029/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[243, 2, 279, 29, 286, 46, 8],⟨areaIndex (4,5,7),true,(251877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[244, 3, 280, 30, 52, 11, 249],⟨areaIndex (5,7,8),true,(16231/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,4, false⟩,[3, 0, 33, 32, 277, 261, 259],⟨areaIndex (3,4,7),true,(6473/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[198, 3, 264, 15, 303, 53, 301],⟨areaIndex (0,1,7),true,(19479/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[199, 4, 265, 16, 199],⟨areaIndex (2,3,7),false,(282971/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,9, false⟩,[200, 5, 266, 17, 240, 261, 237],⟨areaIndex (4,7,9),false,(1149/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[242, 5, 267, 17, 55, 39],⟨areaIndex (0,2,7),true,(27393/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[243, 6, 268, 18, 243],⟨areaIndex (2,4,7),false,(531243/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(531243/1000000)⟩, ⟨areaIndex (0,2,7),true,(27393/250000)⟩, ⟨areaIndex (4,7,9),false,(1149/2000)⟩,
   ⟨areaIndex (2,3,7),false,(282971/500000)⟩, ⟨areaIndex (0,1,7),true,(19479/125000)⟩, ⟨areaIndex (3,4,7),true,(6473/50000)⟩,
   ⟨areaIndex (5,7,8),true,(16231/125000)⟩, ⟨areaIndex (4,5,7),true,(251877/1000000)⟩, ⟨areaIndex (3,5,7),true,(124029/500000)⟩,
   ⟨areaIndex (1,5,8),false,(165601/250000)⟩, ⟨areaIndex (2,7,9),true,(12073/62500)⟩, ⟨areaIndex (2,3,4),false,(130529/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,4, false⟩,[244, 31, 18, 270, 252, 294],⟨areaIndex (0,4,8),false,(55091/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, false⟩,[245, 32, 19, 271, 277, 56],⟨areaIndex (2,3,8),true,(31083/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[246, 33, 20, 272, 13, 14],⟨areaIndex (3,4,8),false,(33139/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[3, 31, 32, 273, 276, 267, 48],⟨areaIndex (3,8,9),true,(26473/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[25, 260, 0, 38, 37, 295, 291],⟨areaIndex (0,7,8),true,(21297/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[7, 260, 35, 33, 299, 296, 49],⟨areaIndex (0,5,8),true,(5999/62500)⟩⟩,
   .regular ⟨.polynomial 37,[1, 268],⟨areaIndex (0,1,3),true,(141267/200000)⟩⟩, .regular ⟨.polynomial 38,[2, 35],⟨areaIndex (0,2,4),true,(718037/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[270, 14],⟨areaIndex (1,3,5),true,(364849/500000)⟩⟩, .regular ⟨.polynomial 40,[271, 15],⟨areaIndex (2,3,5),true,(364849/500000)⟩⟩,
   .regular ⟨.polynomial 41,[38, 16],⟨areaIndex (2,4,5),true,(3707/5000)⟩⟩, .regular ⟨.polynomial 42,[265, 15, 33],⟨areaIndex (0,3,7),false,(42401/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(42401/100000)⟩, ⟨areaIndex (2,4,5),true,(3707/5000)⟩, ⟨areaIndex (2,3,5),true,(364849/500000)⟩,
   ⟨areaIndex (1,3,5),true,(364849/500000)⟩, ⟨areaIndex (0,2,4),true,(718037/1000000)⟩, ⟨areaIndex (0,1,3),true,(141267/200000)⟩,
   ⟨areaIndex (0,5,8),true,(5999/62500)⟩, ⟨areaIndex (0,7,8),true,(21297/200000)⟩, ⟨areaIndex (3,8,9),true,(26473/200000)⟩,
   ⟨areaIndex (3,4,8),false,(33139/200000)⟩, ⟨areaIndex (2,3,8),true,(31083/250000)⟩, ⟨areaIndex (0,4,8),false,(55091/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 66,[16, 7, 51],⟨areaIndex (0,1,8),true,(74043/200000)⟩⟩, .regular ⟨.polynomial 67,[14, 8, 42],⟨areaIndex (0,2,8),true,(327071/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[50, 49, 10],⟨areaIndex (0,3,9),true,(5229/12500)⟩⟩, .regular ⟨.polynomial 46,[13, 44, 277],⟨areaIndex (2,3,7),true,(164173/500000)⟩⟩,
   .regular ⟨.polynomial 47,[285, 45, 22],⟨areaIndex (2,5,8),true,(166931/500000)⟩⟩, .regular ⟨.polynomial 48,[286, 27, 44],⟨areaIndex (2,5,9),true,(209537/500000)⟩⟩,
   .regular ⟨.polynomial 49,[52, 14, 274],⟨areaIndex (3,5,9),true,(85317/200000)⟩⟩, .regular ⟨.polynomial 50,[281, 15, 274],⟨areaIndex (3,7,9),true,(63673/200000)⟩⟩,
   .regular ⟨.polynomial 68,[317, 307, 5, 311, 8],⟨areaIndex (0,5,9),true,(2243/20000)⟩⟩, .regular ⟨.polynomial 52,[297, 4, 11, 291, 265],⟨areaIndex (2,3,8),true,(15583/125000)⟩⟩,
   .regular ⟨.polynomial 53,[298, 4, 295, 11, 225],⟨areaIndex (2,4,9),true,(66629/500000)⟩⟩, .regular ⟨.polynomial 69,[329, 12, 317, 36, 270],⟨areaIndex (0,2,5),true,(1197/12500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(1197/12500)⟩, ⟨areaIndex (2,4,9),true,(66629/500000)⟩, ⟨areaIndex (2,3,8),true,(15583/125000)⟩,
   ⟨areaIndex (0,5,9),true,(2243/20000)⟩, ⟨areaIndex (3,7,9),true,(63673/200000)⟩, ⟨areaIndex (3,5,9),true,(85317/200000)⟩,
   ⟨areaIndex (2,5,9),true,(209537/500000)⟩, ⟨areaIndex (2,5,8),true,(166931/500000)⟩, ⟨areaIndex (2,3,7),true,(164173/500000)⟩,
   ⟨areaIndex (0,3,9),true,(5229/12500)⟩, ⟨areaIndex (0,2,8),true,(327071/1000000)⟩, ⟨areaIndex (0,1,8),true,(74043/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 10,[11, 294, 10, 302, 23],⟨areaIndex (1,2,8),true,(147137/1000000)⟩⟩, .regular ⟨.polynomial 74,[305, 53, 303, 287, 22],⟨areaIndex (1,7,8),true,(27741/250000)⟩⟩,
   .regular ⟨.polynomial 70,[39, 59, 295, 19, 311, 323, 279],⟨areaIndex (1,5,7),true,(59507/500000)⟩⟩, .regular ⟨.polynomial 56,[3, 49, 296, 20, 318, 42, 275],⟨areaIndex (0,2,7),true,(55259/500000)⟩⟩,
   .regular ⟨.polynomial 58,[61, 298, 290, 20, 23, 304, 28],⟨areaIndex (0,3,8),true,(9297/50000)⟩⟩, .regular ⟨.polynomial 14,[23, 6, 285, 21, 8, 299, 273],⟨areaIndex (0,8,9),true,(102723/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[38, 300, 36, 306, 292, 19, 30],⟨areaIndex (3,5,8),true,(101747/500000)⟩⟩, .regular ⟨.polynomial 17,[11, 7, 318, 21, 16, 300, 273],⟨areaIndex (0,3,7),true,(101811/500000)⟩⟩,
   .regular ⟨.polynomial 59,[54, 14, 12, 45, 46, 301, 235],⟨areaIndex (1,7,9),true,(52093/250000)⟩⟩, .regular ⟨.polynomial 71,[22, 295, 16, 38, 303, 41, 36],⟨areaIndex (4,5,8),true,(119483/500000)⟩⟩,
   .regular ⟨.polynomial 60,[15, 304, 16, 299, 307, 0, 237],⟨areaIndex (4,8,9),true,(27803/250000)⟩⟩, .regular ⟨.polynomial 62,[19, 291, 297, 17, 13, 62, 56],⟨areaIndex (2,7,8),true,(114233/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(114233/1000000)⟩, ⟨areaIndex (4,8,9),true,(27803/250000)⟩, ⟨areaIndex (4,5,8),true,(119483/500000)⟩,
   ⟨areaIndex (1,7,9),true,(52093/250000)⟩, ⟨areaIndex (0,3,7),true,(101811/500000)⟩, ⟨areaIndex (3,5,8),true,(101747/500000)⟩,
   ⟨areaIndex (0,8,9),true,(102723/1000000)⟩, ⟨areaIndex (0,3,8),true,(9297/50000)⟩, ⟨areaIndex (0,2,7),true,(55259/500000)⟩,
   ⟨areaIndex (1,5,7),true,(59507/500000)⟩, ⟨areaIndex (1,7,8),true,(27741/250000)⟩, ⟨areaIndex (1,2,8),true,(147137/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 63,[312, 42, 303, 0, 25, 298, 239],⟨areaIndex (4,7,8),true,(105467/1000000)⟩⟩, .regular ⟨.polynomial 23,[28, 324, 334, 4, 343, 17, 291],⟨areaIndex (5,7,9),true,(133733/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[42, 33, 12],⟨areaIndex (0,1,8),true,(373281/1000000)⟩⟩, .regular ⟨.polynomial 26,[11, 326, 49],⟨areaIndex (0,2,9),true,(198343/500000)⟩⟩,
   .regular ⟨.polynomial 27,[15, 318, 310],⟨areaIndex (1,2,4),true,(333137/1000000)⟩⟩, .regular ⟨.polynomial 65,[321, 15, 303],⟨areaIndex (1,3,7),true,(74241/250000)⟩⟩,
   .regular ⟨.polynomial 72,[245, 287, 24],⟨areaIndex (3,5,9),false,(299/400)⟩⟩, .regular ⟨.polynomial 28,[21, 7, 305],⟨areaIndex (2,3,7),true,(331897/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[314, 8, 7],⟨areaIndex (2,4,7),true,(3127/10000)⟩⟩, .regular ⟨.polynomial 30,[314, 9, 51],⟨areaIndex (2,5,8),true,(337081/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 42, 302],⟨areaIndex (3,5,9),true,(428859/1000000)⟩⟩, .regular ⟨.polynomial 32,[13, 12, 303],⟨areaIndex (4,5,9),true,(221589/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(221589/500000)⟩, ⟨areaIndex (3,5,9),true,(428859/1000000)⟩, ⟨areaIndex (2,5,8),true,(337081/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(3127/10000)⟩, ⟨areaIndex (2,3,7),true,(331897/1000000)⟩, ⟨areaIndex (3,5,9),false,(299/400)⟩,
   ⟨areaIndex (1,3,7),true,(74241/250000)⟩, ⟨areaIndex (1,2,4),true,(333137/1000000)⟩, ⟨areaIndex (0,2,9),true,(198343/500000)⟩,
   ⟨areaIndex (0,1,8),true,(373281/1000000)⟩, ⟨areaIndex (5,7,9),true,(133733/1000000)⟩, ⟨areaIndex (4,7,8),true,(105467/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.support 33 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [7, 297] ⟨areaIndex (1,2,3),true,(162841/1000000)⟩, .regular ⟨.polynomial 35,[0],⟨areaIndex (1,2,5),true,(162841/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[40],⟨areaIndex (3,4,5),false,(135151/500000)⟩⟩, .regular ⟨.polynomial 73,[40],⟨areaIndex (2,3,4),false,(1293/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[306, 10, 20, 56, 12, 336, 325],⟨areaIndex (2,7,9),true,(39243/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,5, false⟩,[307, 333, 24, 14, 359, 301],⟨areaIndex (1,5,8),false,(660147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[305, 1, 341, 26, 351, 44, 7],⟨areaIndex (3,5,7),true,(124673/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[306, 2, 342, 27, 349, 44, 7],⟨areaIndex (4,5,7),true,(3171/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[307, 3, 343, 28, 50, 10, 312],⟨areaIndex (5,7,8),true,(130791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,4, false⟩,[3, 0, 31, 30, 340, 324, 322],⟨areaIndex (3,4,7),true,(129851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[261, 3, 327, 14, 366, 51, 364],⟨areaIndex (0,1,7),true,(9743/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[262, 4, 328, 15, 262],⟨areaIndex (2,3,7),false,(282327/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(282327/500000)⟩, ⟨areaIndex (0,1,7),true,(9743/62500)⟩, ⟨areaIndex (3,4,7),true,(129851/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(130791/1000000)⟩, ⟨areaIndex (4,5,7),true,(3171/12500)⟩, ⟨areaIndex (3,5,7),true,(124673/500000)⟩,
   ⟨areaIndex (1,5,8),false,(660147/1000000)⟩, ⟨areaIndex (2,7,9),true,(39243/200000)⟩, ⟨areaIndex (2,3,4),false,(1293/5000)⟩,
   ⟨areaIndex (3,4,5),false,(135151/500000)⟩, ⟨areaIndex (1,2,5),true,(162841/1000000)⟩, ⟨areaIndex (1,2,3),true,(162841/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,4,9, false⟩,[263, 5, 329, 16, 303, 324, 300],⟨areaIndex (4,7,9),false,(573877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[305, 5, 330, 16, 20, 11],⟨areaIndex (1,2,7),true,(46741/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[306, 6, 331, 17, 306],⟨areaIndex (2,4,7),false,(3309/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[307, 7, 332, 18, 307],⟨areaIndex (4,5,7),false,(23521/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,4, false⟩,[308, 30, 18, 334, 316, 358],⟨areaIndex (0,4,8),false,(54521/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, false⟩,[309, 31, 19, 335, 341, 55],⟨areaIndex (2,3,8),true,(125119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[310, 32, 20, 336, 14, 15],⟨areaIndex (3,4,8),false,(81557/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[4, 30, 31, 337, 340, 331, 47],⟨areaIndex (3,8,9),true,(132587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[25, 324, 0, 37, 36, 359, 355],⟨areaIndex (0,7,8),true,(106763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[8, 324, 34, 32, 363, 360, 48],⟨areaIndex (0,5,8),true,(96519/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[1, 332],⟨areaIndex (0,1,3),true,(706613/1000000)⟩⟩, .regular ⟨.polynomial 38,[2, 34],⟨areaIndex (0,2,4),true,(17977/25000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(17977/25000)⟩, ⟨areaIndex (0,1,3),true,(706613/1000000)⟩, ⟨areaIndex (0,5,8),true,(96519/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(106763/1000000)⟩, ⟨areaIndex (3,8,9),true,(132587/1000000)⟩, ⟨areaIndex (3,4,8),false,(81557/500000)⟩,
   ⟨areaIndex (2,3,8),true,(125119/1000000)⟩, ⟨areaIndex (0,4,8),false,(54521/125000)⟩, ⟨areaIndex (4,5,7),false,(23521/50000)⟩,
   ⟨areaIndex (2,4,7),false,(3309/6250)⟩, ⟨areaIndex (1,2,7),true,(46741/500000)⟩, ⟨areaIndex (4,7,9),false,(573877/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 39,[334, 15],⟨areaIndex (1,3,5),true,(730641/1000000)⟩⟩, .regular ⟨.polynomial 40,[335, 16],⟨areaIndex (2,3,5),true,(730641/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[37, 17],⟨areaIndex (2,4,5),true,(185777/250000)⟩⟩, .regular ⟨.polynomial 66,[16, 6, 49],⟨areaIndex (0,1,8),true,(74723/200000)⟩⟩,
   .regular ⟨.polynomial 67,[48, 7, 40],⟨areaIndex (0,2,8),true,(165757/500000)⟩⟩, .regular ⟨.polynomial 43,[48, 47, 9],⟨areaIndex (0,3,9),true,(337/800)⟩⟩,
   .regular ⟨.polynomial 46,[12, 42, 340],⟨areaIndex (2,3,7),true,(5193/15625)⟩⟩, .regular ⟨.polynomial 47,[348, 43, 22],⟨areaIndex (2,5,8),true,(42253/125000)⟩⟩,
   .regular ⟨.polynomial 48,[349, 27, 42],⟨areaIndex (2,5,9),true,(105737/250000)⟩⟩, .regular ⟨.polynomial 49,[50, 13, 337],⟨areaIndex (3,5,9),true,(429081/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[344, 14, 337],⟨areaIndex (3,7,9),true,(318587/1000000)⟩⟩, .regular ⟨.polynomial 52,[359, 3, 9, 353, 327],⟨areaIndex (2,3,8),true,(15669/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(15669/125000)⟩, ⟨areaIndex (3,7,9),true,(318587/1000000)⟩, ⟨areaIndex (3,5,9),true,(429081/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(105737/250000)⟩, ⟨areaIndex (2,5,8),true,(42253/125000)⟩, ⟨areaIndex (2,3,7),true,(5193/15625)⟩,
   ⟨areaIndex (0,3,9),true,(337/800)⟩, ⟨areaIndex (0,2,8),true,(165757/500000)⟩, ⟨areaIndex (0,1,8),true,(74723/200000)⟩,
   ⟨areaIndex (2,4,5),true,(185777/250000)⟩, ⟨areaIndex (2,3,5),true,(730641/1000000)⟩, ⟨areaIndex (1,3,5),true,(730641/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 53,[360, 3, 357, 9, 287],⟨areaIndex (2,4,9),true,(66981/500000)⟩⟩, .regular ⟨.polynomial 75,[36, 349, 368, 358, 33],⟨areaIndex (1,3,9),true,(79449/500000)⟩⟩,
   .regular ⟨.polynomial 69,[392, 11, 380, 36, 333],⟨areaIndex (0,2,5),true,(48083/500000)⟩⟩, .regular ⟨.polynomial 76,[381, 49, 378, 39, 23],⟨areaIndex (0,5,9),true,(28513/250000)⟩⟩,
   .regular ⟨.polynomial 10,[12, 358, 11, 366, 23],⟨areaIndex (1,2,8),true,(37587/250000)⟩⟩, .regular ⟨.polynomial 74,[369, 52, 367, 351, 22],⟨areaIndex (1,7,8),true,(28289/250000)⟩⟩,
   .regular ⟨.polynomial 70,[40, 58, 359, 19, 28, 387, 343],⟨areaIndex (1,5,7),true,(23963/200000)⟩⟩, .regular ⟨.polynomial 56,[4, 49, 360, 20, 382, 42, 339],⟨areaIndex (0,2,7),true,(22233/200000)⟩⟩,
   .regular ⟨.polynomial 58,[60, 362, 354, 20, 23, 368, 29],⟨areaIndex (0,3,8),true,(9353/50000)⟩⟩, .regular ⟨.polynomial 77,[384, 8, 380, 18, 5, 48, 345],⟨areaIndex (5,7,9),true,(133807/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[24, 9, 350, 22, 6, 364, 338],⟨areaIndex (0,8,9),true,(51597/500000)⟩⟩, .regular ⟨.polynomial 15,[40, 365, 38, 371, 357, 20, 32],⟨areaIndex (3,5,8),true,(102467/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(102467/500000)⟩, ⟨areaIndex (0,8,9),true,(51597/500000)⟩, ⟨areaIndex (5,7,9),true,(133807/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(9353/50000)⟩, ⟨areaIndex (0,2,7),true,(22233/200000)⟩, ⟨areaIndex (1,5,7),true,(23963/200000)⟩,
   ⟨areaIndex (1,7,8),true,(28289/250000)⟩, ⟨areaIndex (1,2,8),true,(37587/250000)⟩, ⟨areaIndex (0,5,9),true,(28513/250000)⟩,
   ⟨areaIndex (0,2,5),true,(48083/500000)⟩, ⟨areaIndex (1,3,9),true,(79449/500000)⟩, ⟨areaIndex (2,4,9),true,(66981/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 17,[13, 9, 383, 22, 18, 365, 338],⟨areaIndex (0,3,7),true,(10219/50000)⟩⟩, .regular ⟨.polynomial 59,[55, 16, 14, 47, 11, 366, 300],⟨areaIndex (1,7,9),true,(21197/100000)⟩⟩,
   .regular ⟨.polynomial 71,[23, 360, 18, 40, 368, 43, 38],⟨areaIndex (4,5,8),true,(241193/1000000)⟩⟩, .regular ⟨.polynomial 60,[17, 369, 18, 364, 372, 0, 302],⟨areaIndex (4,8,9),true,(56047/500000)⟩⟩,
   .regular ⟨.polynomial 62,[21, 356, 362, 19, 16, 6, 57],⟨areaIndex (2,7,8),true,(116409/1000000)⟩⟩, .regular ⟨.polynomial 63,[377, 44, 368, 0, 26, 363, 304],⟨areaIndex (4,7,8),true,(21199/200000)⟩⟩,
   .regular ⟨.polynomial 23,[29, 389, 399, 4, 408, 19, 356],⟨areaIndex (5,7,9),true,(839/6250)⟩⟩, .regular ⟨.polynomial 64,[44, 34, 13],⟨areaIndex (0,1,8),true,(375807/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 391, 51],⟨areaIndex (0,2,9),true,(20019/50000)⟩⟩, .regular ⟨.polynomial 27,[16, 383, 375],⟨areaIndex (1,2,4),true,(84087/250000)⟩⟩,
   .regular ⟨.polynomial 65,[386, 16, 368],⟨areaIndex (1,3,7),true,(74789/250000)⟩⟩, .regular ⟨.polynomial 72,[310, 352, 26],⟨areaIndex (3,5,9),false,(371813/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(371813/500000)⟩, ⟨areaIndex (1,3,7),true,(74789/250000)⟩, ⟨areaIndex (1,2,4),true,(84087/250000)⟩,
   ⟨areaIndex (0,2,9),true,(20019/50000)⟩, ⟨areaIndex (0,1,8),true,(375807/1000000)⟩, ⟨areaIndex (5,7,9),true,(839/6250)⟩,
   ⟨areaIndex (4,7,8),true,(21199/200000)⟩, ⟨areaIndex (2,7,8),true,(116409/1000000)⟩, ⟨areaIndex (4,8,9),true,(56047/500000)⟩,
   ⟨areaIndex (4,5,8),true,(241193/1000000)⟩, ⟨areaIndex (1,7,9),true,(21197/100000)⟩, ⟨areaIndex (0,3,7),true,(10219/50000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 28,[24, 7, 370],⟨areaIndex (2,3,7),true,(334761/1000000)⟩⟩, .regular ⟨.polynomial 29,[379, 8, 7],⟨areaIndex (2,4,7),true,(78851/250000)⟩⟩,
   .regular ⟨.polynomial 30,[379, 9, 53],⟨areaIndex (2,5,8),true,(1701/5000)⟩⟩, .regular ⟨.polynomial 31,[15, 43, 367],⟨areaIndex (3,5,9),true,(430521/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 12, 368],⟨areaIndex (4,5,9),true,(446287/1000000)⟩⟩, .support 33 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [7, 362] ⟨areaIndex (1,2,3),true,(164411/1000000)⟩,
   .regular ⟨.polynomial 35,[0],⟨areaIndex (1,2,5),true,(164411/1000000)⟩⟩, .regular ⟨.polynomial 36,[41],⟨areaIndex (3,4,5),false,(269359/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[41],⟨areaIndex (2,3,4),false,(64223/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[371, 10, 20, 58, 12, 401, 390],⟨areaIndex (2,7,9),true,(99121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,1,5, false⟩,[372, 398, 25, 14, 424, 366],⟨areaIndex (1,5,8),false,(329443/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[370, 1, 406, 27, 416, 45, 7],⟨areaIndex (3,5,7),true,(12507/50000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(12507/50000)⟩, ⟨areaIndex (1,5,8),false,(329443/500000)⟩, ⟨areaIndex (2,7,9),true,(99121/500000)⟩,
   ⟨areaIndex (2,3,4),false,(64223/250000)⟩, ⟨areaIndex (3,4,5),false,(269359/1000000)⟩, ⟨areaIndex (1,2,5),true,(164411/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(164411/1000000)⟩, ⟨areaIndex (4,5,9),true,(446287/1000000)⟩, ⟨areaIndex (3,5,9),true,(430521/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(1701/5000)⟩, ⟨areaIndex (2,4,7),true,(78851/250000)⟩, ⟨areaIndex (2,3,7),true,(334761/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[371, 2, 407, 28, 414, 45, 7],⟨areaIndex (4,5,7),true,(254867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[372, 3, 408, 29, 51, 10, 377],⟨areaIndex (5,7,8),true,(32861/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,4, false⟩,[3, 0, 32, 31, 405, 389, 387],⟨areaIndex (3,4,7),true,(26021/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[326, 3, 392, 14, 431, 52, 429],⟨areaIndex (0,1,7),true,(155917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[327, 4, 393, 15, 327],⟨areaIndex (2,3,7),false,(28193/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,9, false⟩,[328, 5, 394, 16, 368, 389, 365],⟨areaIndex (4,7,9),false,(573493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[370, 5, 395, 16, 20, 11],⟨areaIndex (1,2,7),true,(94891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[371, 6, 396, 17, 371],⟨areaIndex (2,4,7),false,(528253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[372, 7, 397, 18, 372],⟨areaIndex (4,5,7),false,(116929/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,4, false⟩,[373, 30, 18, 399, 381, 423],⟨areaIndex (0,4,8),false,(433049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, false⟩,[374, 31, 19, 400, 406, 56],⟨areaIndex (2,3,8),true,(6283/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[375, 32, 20, 401, 14, 15],⟨areaIndex (3,4,8),false,(80667/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(80667/500000)⟩, ⟨areaIndex (2,3,8),true,(6283/50000)⟩, ⟨areaIndex (0,4,8),false,(433049/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(116929/250000)⟩, ⟨areaIndex (2,4,7),false,(528253/1000000)⟩, ⟨areaIndex (1,2,7),true,(94891/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(573493/1000000)⟩, ⟨areaIndex (2,3,7),false,(28193/50000)⟩, ⟨areaIndex (0,1,7),true,(155917/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(26021/200000)⟩, ⟨areaIndex (5,7,8),true,(32861/250000)⟩, ⟨areaIndex (4,5,7),true,(254867/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[4, 30, 31, 402, 405, 396, 49],⟨areaIndex (3,8,9),true,(26543/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[25, 389, 0, 37, 36, 424, 420],⟨areaIndex (0,7,8),true,(106929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[8, 389, 34, 32, 428, 425, 46],⟨areaIndex (0,5,8),true,(9689/100000)⟩⟩, .regular ⟨.polynomial 37,[1, 397],⟨areaIndex (0,1,3),true,(706779/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[2, 34],⟨areaIndex (0,2,4),true,(359887/500000)⟩⟩, .regular ⟨.polynomial 40,[399, 15],⟨areaIndex (2,3,5),true,(365647/500000)⟩⟩,
   .regular ⟨.polynomial 41,[36, 16],⟨areaIndex (2,4,5),true,(744289/1000000)⟩⟩, .regular ⟨.polynomial 66,[15, 5, 49],⟨areaIndex (0,1,8),true,(188001/500000)⟩⟩,
   .regular ⟨.polynomial 67,[48, 6, 39],⟨areaIndex (0,2,8),true,(334503/1000000)⟩⟩, .regular ⟨.polynomial 43,[48, 46, 8],⟨areaIndex (0,3,9),true,(422969/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 41, 404],⟨areaIndex (2,3,7),true,(335069/1000000)⟩⟩, .regular ⟨.polynomial 47,[412, 42, 21],⟨areaIndex (2,5,8),true,(340853/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(340853/1000000)⟩, ⟨areaIndex (2,3,7),true,(335069/1000000)⟩, ⟨areaIndex (0,3,9),true,(422969/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(334503/1000000)⟩, ⟨areaIndex (0,1,8),true,(188001/500000)⟩, ⟨areaIndex (2,4,5),true,(744289/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(365647/500000)⟩, ⟨areaIndex (0,2,4),true,(359887/500000)⟩, ⟨areaIndex (0,1,3),true,(706779/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(9689/100000)⟩, ⟨areaIndex (0,7,8),true,(106929/1000000)⟩, ⟨areaIndex (3,8,9),true,(26543/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 48,[413, 26, 41],⟨areaIndex (2,5,9),true,(212741/500000)⟩⟩, .regular ⟨.polynomial 49,[49, 12, 401],⟨areaIndex (3,5,9),true,(430649/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[408, 13, 401],⟨areaIndex (3,7,9),true,(63743/200000)⟩⟩, .regular ⟨.polynomial 52,[423, 3, 9, 417, 391],⟨areaIndex (2,3,8),true,(62911/500000)⟩⟩,
   .regular ⟨.polynomial 53,[424, 3, 421, 9, 351],⟨areaIndex (2,4,9),true,(134429/1000000)⟩⟩, .regular ⟨.polynomial 69,[455, 10, 443, 34, 396],⟨areaIndex (0,2,5),true,(48229/500000)⟩⟩,
   .regular ⟨.polynomial 76,[444, 47, 441, 37, 21],⟨areaIndex (0,5,9),true,(115431/1000000)⟩⟩, .regular ⟨.polynomial 10,[11, 421, 10, 429, 21],⟨areaIndex (1,2,8),true,(30517/200000)⟩⟩,
   .regular ⟨.polynomial 74,[432, 50, 430, 414, 20],⟨areaIndex (1,7,8),true,(114709/1000000)⟩⟩, .regular ⟨.polynomial 70,[38, 56, 422, 17, 26, 450, 406],⟨areaIndex (1,5,7),true,(120473/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[4, 47, 423, 18, 445, 40, 402],⟨areaIndex (0,2,7),true,(6977/62500)⟩⟩, .regular ⟨.polynomial 58,[58, 425, 417, 18, 21, 431, 27],⟨areaIndex (0,3,8),true,(93887/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(93887/500000)⟩, ⟨areaIndex (0,2,7),true,(6977/62500)⟩, ⟨areaIndex (1,5,7),true,(120473/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(114709/1000000)⟩, ⟨areaIndex (1,2,8),true,(30517/200000)⟩, ⟨areaIndex (0,5,9),true,(115431/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(48229/500000)⟩, ⟨areaIndex (2,4,9),true,(134429/1000000)⟩, ⟨areaIndex (2,3,8),true,(62911/500000)⟩,
   ⟨areaIndex (3,7,9),true,(63743/200000)⟩, ⟨areaIndex (3,5,9),true,(430649/1000000)⟩, ⟨areaIndex (2,5,9),true,(212741/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 77,[447, 7, 443, 17, 5, 46, 408],⟨areaIndex (5,7,9),true,(134831/1000000)⟩⟩, .regular ⟨.polynomial 14,[22, 8, 413, 20, 6, 427, 401],⟨areaIndex (0,8,9),true,(103523/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[38, 428, 36, 434, 420, 19, 30],⟨areaIndex (3,5,8),true,(25737/125000)⟩⟩, .regular ⟨.polynomial 17,[12, 9, 446, 21, 17, 428, 401],⟨areaIndex (0,3,7),true,(3201/15625)⟩⟩,
   .regular ⟨.polynomial 71,[21, 422, 16, 37, 430, 40, 35],⟨areaIndex (4,5,8),true,(30333/125000)⟩⟩, .regular ⟨.polynomial 60,[15, 431, 16, 426, 434, 0, 364],⟨areaIndex (4,8,9),true,(22533/200000)⟩⟩,
   .regular ⟨.polynomial 62,[19, 418, 424, 17, 14, 5, 54],⟨areaIndex (2,7,8),true,(11793/100000)⟩⟩, .regular ⟨.polynomial 63,[439, 41, 430, 0, 24, 425, 366],⟨areaIndex (4,7,8),true,(106361/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[40, 30, 11],⟨areaIndex (0,1,8),true,(75511/200000)⟩⟩, .regular ⟨.polynomial 26,[10, 452, 47],⟨areaIndex (0,2,9),true,(201437/500000)⟩⟩,
   .regular ⟨.polynomial 27,[14, 444, 436],⟨areaIndex (1,2,4),true,(67717/200000)⟩⟩, .regular ⟨.polynomial 65,[447, 14, 429],⟨areaIndex (1,3,7),true,(300709/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(300709/1000000)⟩, ⟨areaIndex (1,2,4),true,(67717/200000)⟩, ⟨areaIndex (0,2,9),true,(201437/500000)⟩,
   ⟨areaIndex (0,1,8),true,(75511/200000)⟩, ⟨areaIndex (4,7,8),true,(106361/1000000)⟩, ⟨areaIndex (2,7,8),true,(11793/100000)⟩,
   ⟨areaIndex (4,8,9),true,(22533/200000)⟩, ⟨areaIndex (4,5,8),true,(30333/125000)⟩, ⟨areaIndex (0,3,7),true,(3201/15625)⟩,
   ⟨areaIndex (3,5,8),true,(25737/125000)⟩, ⟨areaIndex (0,8,9),true,(103523/1000000)⟩, ⟨areaIndex (5,7,9),true,(134831/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 72,[371, 413, 23],⟨areaIndex (3,5,9),false,(185273/250000)⟩⟩, .regular ⟨.polynomial 28,[21, 6, 431],⟨areaIndex (2,3,7),true,(21047/62500)⟩⟩,
   .regular ⟨.polynomial 29,[440, 7, 6],⟨areaIndex (2,4,7),true,(317291/1000000)⟩⟩, .regular ⟨.polynomial 30,[440, 8, 49],⟨areaIndex (2,5,8),true,(171187/500000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 39, 428],⟨areaIndex (3,5,9),true,(431611/1000000)⟩⟩, .regular ⟨.polynomial 32,[12, 11, 429],⟨areaIndex (4,5,9),true,(448329/1000000)⟩⟩,
   .support 33 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [7, 423] ⟨areaIndex (1,2,3),true,(2586/15625)⟩, .regular ⟨.polynomial 35,[0],⟨areaIndex (1,2,5),true,(2586/15625)⟩⟩,
   .regular ⟨.polynomial 36,[38],⟨areaIndex (3,4,5),false,(134353/500000)⟩⟩, .regular ⟨.polynomial 73,[38],⟨areaIndex (2,3,4),false,(255711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[432, 10, 18, 54, 12, 462, 451],⟨areaIndex (2,7,9),true,(199647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,5, false⟩,[433, 459, 23, 14, 485, 427],⟨areaIndex (1,5,8),false,(658081/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(658081/1000000)⟩, ⟨areaIndex (2,7,9),true,(199647/1000000)⟩, ⟨areaIndex (2,3,4),false,(255711/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(134353/500000)⟩, ⟨areaIndex (1,2,5),true,(2586/15625)⟩, ⟨areaIndex (1,2,3),true,(2586/15625)⟩,
   ⟨areaIndex (4,5,9),true,(448329/1000000)⟩, ⟨areaIndex (3,5,9),true,(431611/1000000)⟩, ⟨areaIndex (2,5,8),true,(171187/500000)⟩,
   ⟨areaIndex (2,4,7),true,(317291/1000000)⟩, ⟨areaIndex (2,3,7),true,(21047/62500)⟩, ⟨areaIndex (3,5,9),false,(185273/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[431, 1, 467, 25, 477, 42, 7],⟨areaIndex (3,5,7),true,(62673/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[432, 2, 468, 26, 475, 42, 7],⟨areaIndex (4,5,7),true,(255683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[433, 3, 469, 27, 47, 10, 438],⟨areaIndex (5,7,8),true,(1319/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,4, false⟩,[3, 0, 30, 29, 466, 450, 448],⟨areaIndex (3,4,7),true,(3257/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[387, 3, 453, 14, 492, 48, 490],⟨areaIndex (0,1,7),true,(77967/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[388, 4, 454, 15, 388],⟨areaIndex (2,3,7),false,(140827/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[430, 4, 455, 15, 19, 10],⟨areaIndex (1,2,7),true,(47939/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[431, 5, 456, 16, 431],⟨areaIndex (2,4,7),false,(527437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[432, 6, 457, 17, 432],⟨areaIndex (4,5,7),false,(465829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[433, 7, 458, 18, 432, 429],⟨areaIndex (4,7,9),false,(286577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,4, false⟩,[434, 29, 18, 460, 442, 484],⟨areaIndex (0,4,8),false,(3447/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, false⟩,[435, 30, 19, 461, 467, 53],⟨areaIndex (2,3,8),true,(126037/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(126037/1000000)⟩, ⟨areaIndex (0,4,8),false,(3447/8000)⟩, ⟨areaIndex (4,7,9),false,(286577/500000)⟩,
   ⟨areaIndex (4,5,7),false,(465829/1000000)⟩, ⟨areaIndex (2,4,7),false,(527437/1000000)⟩, ⟨areaIndex (1,2,7),true,(47939/500000)⟩,
   ⟨areaIndex (2,3,7),false,(140827/250000)⟩, ⟨areaIndex (0,1,7),true,(77967/500000)⟩, ⟨areaIndex (3,4,7),true,(3257/25000)⟩,
   ⟨areaIndex (5,7,8),true,(1319/10000)⟩, ⟨areaIndex (4,5,7),true,(255683/1000000)⟩, ⟨areaIndex (3,5,7),true,(62673/250000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[436, 31, 20, 462, 14, 15],⟨areaIndex (3,4,8),false,(160101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[5, 29, 30, 463, 466, 457, 46],⟨areaIndex (3,8,9),true,(132799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[25, 450, 0, 35, 34, 485, 481],⟨areaIndex (0,7,8),true,(107037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[5, 450, 33, 31, 489, 486, 44],⟨areaIndex (0,5,8),true,(48581/500000)⟩⟩,
   .regular ⟨.polynomial 37,[1, 458],⟨areaIndex (0,1,3),true,(706887/1000000)⟩⟩, .regular ⟨.polynomial 38,[2, 33],⟨areaIndex (0,2,4),true,(90031/125000)⟩⟩,
   .regular ⟨.polynomial 40,[460, 15],⟨areaIndex (2,3,5),true,(2927/4000)⟩⟩, .regular ⟨.polynomial 41,[35, 16],⟨areaIndex (2,4,5),true,(745111/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[15, 5, 47],⟨areaIndex (0,1,8),true,(4721/12500)⟩⟩, .regular ⟨.polynomial 67,[46, 6, 38],⟨areaIndex (0,2,8),true,(336599/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[46, 44, 8],⟨areaIndex (0,3,9),true,(13253/31250)⟩⟩, .regular ⟨.polynomial 46,[11, 40, 465],⟨areaIndex (2,3,7),true,(336967/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(336967/1000000)⟩, ⟨areaIndex (0,3,9),true,(13253/31250)⟩, ⟨areaIndex (0,2,8),true,(336599/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(4721/12500)⟩, ⟨areaIndex (2,4,5),true,(745111/1000000)⟩, ⟨areaIndex (2,3,5),true,(2927/4000)⟩,
   ⟨areaIndex (0,2,4),true,(90031/125000)⟩, ⟨areaIndex (0,1,3),true,(706887/1000000)⟩, ⟨areaIndex (0,5,8),true,(48581/500000)⟩,
   ⟨areaIndex (0,7,8),true,(107037/1000000)⟩, ⟨areaIndex (3,8,9),true,(132799/1000000)⟩, ⟨areaIndex (3,4,8),false,(160101/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 47,[473, 41, 21],⟨areaIndex (2,5,8),true,(34283/100000)⟩⟩, .regular ⟨.polynomial 48,[474, 26, 48],⟨areaIndex (2,5,9),true,(213739/500000)⟩⟩,
   .regular ⟨.polynomial 49,[47, 12, 462],⟨areaIndex (3,5,9),true,(86339/200000)⟩⟩, .regular ⟨.polynomial 50,[469, 13, 462],⟨areaIndex (3,7,9),true,(318799/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[484, 3, 9, 478, 452],⟨areaIndex (2,3,8),true,(126149/1000000)⟩⟩, .regular ⟨.polynomial 53,[485, 3, 482, 9, 412],⟨areaIndex (2,4,9),true,(67393/500000)⟩⟩,
   .regular ⟨.polynomial 69,[516, 10, 504, 34, 457],⟨areaIndex (0,2,5),true,(96661/1000000)⟩⟩, .regular ⟨.polynomial 76,[505, 54, 502, 37, 22],⟨areaIndex (0,5,9),true,(14553/125000)⟩⟩,
   .regular ⟨.polynomial 10,[11, 482, 10, 490, 21],⟨areaIndex (1,2,8),true,(154169/1000000)⟩⟩, .regular ⟨.polynomial 74,[493, 49, 491, 475, 20],⟨areaIndex (1,7,8),true,(23161/200000)⟩⟩,
   .regular ⟨.polynomial 70,[38, 54, 483, 17, 27, 511, 467],⟨areaIndex (1,5,7),true,(30231/250000)⟩⟩, .regular ⟨.polynomial 56,[4, 47, 484, 18, 506, 40, 463],⟨areaIndex (0,2,7),true,(111959/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(111959/1000000)⟩, ⟨areaIndex (1,5,7),true,(30231/250000)⟩, ⟨areaIndex (1,7,8),true,(23161/200000)⟩,
   ⟨areaIndex (1,2,8),true,(154169/1000000)⟩, ⟨areaIndex (0,5,9),true,(14553/125000)⟩, ⟨areaIndex (0,2,5),true,(96661/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(67393/500000)⟩, ⟨areaIndex (2,3,8),true,(126149/1000000)⟩, ⟨areaIndex (3,7,9),true,(318799/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(86339/200000)⟩, ⟨areaIndex (2,5,9),true,(213739/500000)⟩, ⟨areaIndex (2,5,8),true,(34283/100000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 58,[56, 486, 478, 18, 21, 492, 28],⟨areaIndex (0,3,8),true,(188259/1000000)⟩⟩, .regular ⟨.polynomial 77,[508, 7, 504, 17, 5, 46, 469],⟨areaIndex (5,7,9),true,(33891/250000)⟩⟩,
   .regular ⟨.polynomial 14,[22, 8, 474, 20, 6, 488, 462],⟨areaIndex (0,8,9),true,(1297/12500)⟩⟩, .regular ⟨.polynomial 15,[38, 489, 36, 495, 481, 19, 31],⟨areaIndex (3,5,8),true,(206563/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[12, 9, 507, 21, 17, 489, 462],⟨areaIndex (0,3,7),true,(20519/100000)⟩⟩, .regular ⟨.polynomial 71,[21, 483, 16, 37, 491, 40, 35],⟨areaIndex (4,5,8),true,(243691/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[15, 492, 16, 487, 495, 0, 425],⟨areaIndex (4,8,9),true,(113083/1000000)⟩⟩, .regular ⟨.polynomial 62,[19, 479, 485, 17, 14, 5, 54],⟨areaIndex (2,7,8),true,(59503/500000)⟩⟩,
   .regular ⟨.polynomial 63,[500, 41, 491, 0, 24, 486, 427],⟨areaIndex (4,7,8),true,(53309/500000)⟩⟩, .regular ⟨.polynomial 64,[40, 30, 11],⟨areaIndex (0,1,8),true,(47347/125000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 513, 47],⟨areaIndex (0,2,9),true,(202303/500000)⟩⟩, .regular ⟨.polynomial 27,[14, 505, 497],⟨areaIndex (1,2,4),true,(340169/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(340169/1000000)⟩, ⟨areaIndex (0,2,9),true,(202303/500000)⟩, ⟨areaIndex (0,1,8),true,(47347/125000)⟩,
   ⟨areaIndex (4,7,8),true,(53309/500000)⟩, ⟨areaIndex (2,7,8),true,(59503/500000)⟩, ⟨areaIndex (4,8,9),true,(113083/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(243691/1000000)⟩, ⟨areaIndex (0,3,7),true,(20519/100000)⟩, ⟨areaIndex (3,5,8),true,(206563/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(1297/12500)⟩, ⟨areaIndex (5,7,9),true,(33891/250000)⟩, ⟨areaIndex (0,3,8),true,(188259/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 65,[508, 14, 490],⟨areaIndex (1,3,7),true,(60361/200000)⟩⟩, .regular ⟨.polynomial 72,[432, 474, 23],⟨areaIndex (3,5,9),false,(92387/125000)⟩⟩,
   .regular ⟨.polynomial 28,[21, 6, 492],⟨areaIndex (2,3,7),true,(67631/200000)⟩⟩, .regular ⟨.polynomial 29,[501, 7, 6],⟨areaIndex (2,4,7),true,(9957/31250)⟩⟩,
   .regular ⟨.polynomial 30,[501, 8, 49],⟨areaIndex (2,5,8),true,(171953/500000)⟩⟩, .regular ⟨.polynomial 31,[13, 39, 489],⟨areaIndex (3,5,9),true,(216181/500000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 11, 490],⟨areaIndex (4,5,9),true,(224887/500000)⟩⟩, .support 33 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [7, 484] ⟨areaIndex (1,2,3),true,(83139/500000)⟩,
   .regular ⟨.polynomial 35,[0],⟨areaIndex (1,2,5),true,(83139/500000)⟩⟩, .regular ⟨.polynomial 36,[38],⟨areaIndex (3,4,5),false,(1073/4000)⟩⟩,
   .regular ⟨.polynomial 73,[38],⟨areaIndex (2,3,4),false,(254889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[493, 10, 18, 54, 12, 523, 512],⟨areaIndex (2,7,9),true,(100317/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(100317/500000)⟩, ⟨areaIndex (2,3,4),false,(254889/1000000)⟩, ⟨areaIndex (3,4,5),false,(1073/4000)⟩,
   ⟨areaIndex (1,2,5),true,(83139/500000)⟩, ⟨areaIndex (1,2,3),true,(83139/500000)⟩, ⟨areaIndex (4,5,9),true,(224887/500000)⟩,
   ⟨areaIndex (3,5,9),true,(216181/500000)⟩, ⟨areaIndex (2,5,8),true,(171953/500000)⟩, ⟨areaIndex (2,4,7),true,(9957/31250)⟩,
   ⟨areaIndex (2,3,7),true,(67631/200000)⟩, ⟨areaIndex (3,5,9),false,(92387/125000)⟩, ⟨areaIndex (1,3,7),true,(60361/200000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,1,5, false⟩,[494, 520, 23, 14, 546, 488],⟨areaIndex (1,5,8),false,(131507/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[492, 1, 528, 25, 538, 42, 7],⟨areaIndex (3,5,7),true,(251077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[493, 2, 529, 26, 536, 42, 7],⟨areaIndex (4,5,7),true,(128129/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[494, 3, 530, 27, 47, 10, 499],⟨areaIndex (5,7,8),true,(66113/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,4, false⟩,[3, 0, 30, 29, 527, 511, 509],⟨areaIndex (3,4,7),true,(130403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[448, 3, 514, 14, 553, 48, 551],⟨areaIndex (0,1,7),true,(31189/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[449, 4, 515, 15, 449],⟨areaIndex (2,3,7),false,(562923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[491, 4, 516, 15, 19, 10],⟨areaIndex (1,2,7),true,(4829/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[492, 5, 517, 16, 492],⟨areaIndex (2,4,7),false,(263431/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[493, 6, 518, 17, 493],⟨areaIndex (4,5,7),false,(29031/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[494, 7, 519, 18, 493, 490],⟨areaIndex (4,7,9),false,(286433/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,4, false⟩,[495, 29, 18, 521, 503, 545],⟨areaIndex (0,4,8),false,(429343/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(429343/1000000)⟩, ⟨areaIndex (4,7,9),false,(286433/500000)⟩, ⟨areaIndex (4,5,7),false,(29031/62500)⟩,
   ⟨areaIndex (2,4,7),false,(263431/500000)⟩, ⟨areaIndex (1,2,7),true,(4829/50000)⟩, ⟨areaIndex (2,3,7),false,(562923/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(31189/200000)⟩, ⟨areaIndex (3,4,7),true,(130403/1000000)⟩, ⟨areaIndex (5,7,8),true,(66113/500000)⟩,
   ⟨areaIndex (4,5,7),true,(128129/500000)⟩, ⟨areaIndex (3,5,7),true,(251077/1000000)⟩, ⟨areaIndex (1,5,8),false,(131507/200000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,3, false⟩,[496, 30, 19, 522, 528, 53],⟨areaIndex (2,3,8),true,(63151/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[497, 31, 20, 523, 14, 15],⟨areaIndex (3,4,8),false,(159237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[5, 29, 30, 524, 527, 518, 46],⟨areaIndex (3,8,9),true,(132857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[25, 511, 0, 35, 34, 546, 542],⟨areaIndex (0,7,8),true,(26779/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[5, 511, 33, 31, 550, 547, 44],⟨areaIndex (0,5,8),true,(97359/1000000)⟩⟩, .regular ⟨.polynomial 37,[1, 519],⟨areaIndex (0,1,3),true,(353483/500000)⟩⟩,
   .regular ⟨.polynomial 38,[2, 33],⟨areaIndex (0,2,4),true,(90073/125000)⟩⟩, .regular ⟨.polynomial 40,[521, 15],⟨areaIndex (2,3,5),true,(183019/250000)⟩⟩,
   .regular ⟨.polynomial 41,[35, 16],⟨areaIndex (2,4,5),true,(372847/500000)⟩⟩, .regular ⟨.polynomial 66,[15, 5, 47],⟨areaIndex (0,1,8),true,(189433/500000)⟩⟩,
   .regular ⟨.polynomial 67,[46, 6, 38],⟨areaIndex (0,2,8),true,(338081/1000000)⟩⟩, .regular ⟨.polynomial 43,[46, 44, 8],⟨areaIndex (0,3,9),true,(106219/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(106219/250000)⟩, ⟨areaIndex (0,2,8),true,(338081/1000000)⟩, ⟨areaIndex (0,1,8),true,(189433/500000)⟩,
   ⟨areaIndex (2,4,5),true,(372847/500000)⟩, ⟨areaIndex (2,3,5),true,(183019/250000)⟩, ⟨areaIndex (0,2,4),true,(90073/125000)⟩,
   ⟨areaIndex (0,1,3),true,(353483/500000)⟩, ⟨areaIndex (0,5,8),true,(97359/1000000)⟩, ⟨areaIndex (0,7,8),true,(26779/250000)⟩,
   ⟨areaIndex (3,8,9),true,(132857/1000000)⟩, ⟨areaIndex (3,4,8),false,(159237/1000000)⟩, ⟨areaIndex (2,3,8),true,(63151/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 46,[11, 40, 526],⟨areaIndex (2,3,7),true,(84577/250000)⟩⟩, .regular ⟨.polynomial 47,[534, 41, 21],⟨areaIndex (2,5,8),true,(43029/125000)⟩⟩,
   .regular ⟨.polynomial 48,[535, 26, 48],⟨areaIndex (2,5,9),true,(214599/500000)⟩⟩, .regular ⟨.polynomial 49,[47, 12, 523],⟨areaIndex (3,5,9),true,(21621/50000)⟩⟩,
   .regular ⟨.polynomial 50,[530, 13, 523],⟨areaIndex (3,7,9),true,(318857/1000000)⟩⟩, .regular ⟨.polynomial 52,[545, 3, 9, 539, 513],⟨areaIndex (2,3,8),true,(63191/500000)⟩⟩,
   .regular ⟨.polynomial 53,[546, 3, 543, 9, 473],⟨areaIndex (2,4,9),true,(135081/1000000)⟩⟩, .regular ⟨.polynomial 69,[577, 10, 565, 34, 518],⟨areaIndex (0,2,5),true,(19361/200000)⟩⟩,
   .regular ⟨.polynomial 76,[566, 54, 563, 37, 22],⟨areaIndex (0,5,9),true,(58597/500000)⟩⟩, .regular ⟨.polynomial 10,[11, 543, 10, 551, 21],⟨areaIndex (1,2,8),true,(155297/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[554, 49, 552, 536, 20],⟨areaIndex (1,7,8),true,(116583/1000000)⟩⟩, .regular ⟨.polynomial 70,[38, 54, 544, 17, 27, 572, 528],⟨areaIndex (1,5,7),true,(60621/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(60621/500000)⟩, ⟨areaIndex (1,7,8),true,(116583/1000000)⟩, ⟨areaIndex (1,2,8),true,(155297/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(58597/500000)⟩, ⟨areaIndex (0,2,5),true,(19361/200000)⟩, ⟨areaIndex (2,4,9),true,(135081/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(63191/500000)⟩, ⟨areaIndex (3,7,9),true,(318857/1000000)⟩, ⟨areaIndex (3,5,9),true,(21621/50000)⟩,
   ⟨areaIndex (2,5,9),true,(214599/500000)⟩, ⟨areaIndex (2,5,8),true,(43029/125000)⟩, ⟨areaIndex (2,3,7),true,(84577/250000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 56,[4, 47, 545, 18, 567, 40, 524],⟨areaIndex (0,2,7),true,(1753/15625)⟩⟩, .regular ⟨.polynomial 58,[56, 547, 539, 18, 21, 553, 28],⟨areaIndex (0,3,8),true,(943/5000)⟩⟩,
   .regular ⟨.polynomial 77,[569, 7, 565, 17, 5, 46, 530],⟨areaIndex (5,7,9),true,(68057/500000)⟩⟩, .regular ⟨.polynomial 14,[22, 8, 535, 20, 6, 549, 523],⟨areaIndex (0,8,9),true,(5197/50000)⟩⟩,
   .regular ⟨.polynomial 15,[38, 550, 36, 556, 542, 19, 31],⟨areaIndex (3,5,8),true,(51759/250000)⟩⟩, .regular ⟨.polynomial 17,[12, 9, 568, 21, 17, 550, 523],⟨areaIndex (0,3,7),true,(205419/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[21, 544, 16, 37, 552, 40, 35],⟨areaIndex (4,5,8),true,(122209/500000)⟩⟩, .regular ⟨.polynomial 60,[15, 553, 16, 548, 556, 0, 486],⟨areaIndex (4,8,9),true,(1772/15625)⟩⟩,
   .regular ⟨.polynomial 62,[19, 540, 546, 17, 14, 5, 54],⟨areaIndex (2,7,8),true,(119849/1000000)⟩⟩, .regular ⟨.polynomial 63,[561, 41, 552, 0, 24, 547, 488],⟨areaIndex (4,7,8),true,(13351/125000)⟩⟩,
   .regular ⟨.polynomial 64,[40, 30, 11],⟨areaIndex (0,1,8),true,(94911/250000)⟩⟩, .regular ⟨.polynomial 26,[10, 574, 47],⟨areaIndex (0,2,9),true,(202913/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(202913/500000)⟩, ⟨areaIndex (0,1,8),true,(94911/250000)⟩, ⟨areaIndex (4,7,8),true,(13351/125000)⟩,
   ⟨areaIndex (2,7,8),true,(119849/1000000)⟩, ⟨areaIndex (4,8,9),true,(1772/15625)⟩, ⟨areaIndex (4,5,8),true,(122209/500000)⟩,
   ⟨areaIndex (0,3,7),true,(205419/1000000)⟩, ⟨areaIndex (3,5,8),true,(51759/250000)⟩, ⟨areaIndex (0,8,9),true,(5197/50000)⟩,
   ⟨areaIndex (5,7,9),true,(68057/500000)⟩, ⟨areaIndex (0,3,8),true,(943/5000)⟩, ⟨areaIndex (0,2,7),true,(1753/15625)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 27,[14, 566, 558],⟨areaIndex (1,2,4),true,(341297/1000000)⟩⟩, .regular ⟨.polynomial 65,[569, 14, 551],⟨areaIndex (1,3,7),true,(302583/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[493, 535, 23],⟨areaIndex (3,5,9),false,(23043/31250)⟩⟩, .regular ⟨.polynomial 28,[21, 6, 553],⟨areaIndex (2,3,7),true,(339231/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[562, 7, 6],⟨areaIndex (2,4,7),true,(319657/1000000)⟩⟩, .regular ⟨.polynomial 30,[562, 8, 49],⟨areaIndex (2,5,8),true,(13803/40000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 39, 550],⟨areaIndex (3,5,9),true,(432893/1000000)⟩⟩, .regular ⟨.polynomial 32,[12, 11, 551],⟨areaIndex (4,5,9),true,(225413/500000)⟩⟩,
   .support 33 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [7, 545] ⟨areaIndex (1,2,3),true,(16683/100000)⟩, .regular ⟨.polynomial 35,[0],⟨areaIndex (1,2,5),true,(16683/100000)⟩⟩,
   .regular ⟨.polynomial 36,[38],⟨areaIndex (3,4,5),false,(66981/250000)⟩⟩, .regular ⟨.polynomial 73,[38],⟨areaIndex (2,3,4),false,(127153/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(127153/500000)⟩, ⟨areaIndex (3,4,5),false,(66981/250000)⟩, ⟨areaIndex (1,2,5),true,(16683/100000)⟩,
   ⟨areaIndex (1,2,3),true,(16683/100000)⟩, ⟨areaIndex (4,5,9),true,(225413/500000)⟩, ⟨areaIndex (3,5,9),true,(432893/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(13803/40000)⟩, ⟨areaIndex (2,4,7),true,(319657/1000000)⟩, ⟨areaIndex (2,3,7),true,(339231/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(23043/31250)⟩, ⟨areaIndex (1,3,7),true,(302583/1000000)⟩, ⟨areaIndex (1,2,4),true,(341297/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[554, 10, 18, 54, 12, 584, 573],⟨areaIndex (2,7,9),true,(100667/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,5, false⟩,[555, 581, 23, 14, 607, 549],⟨areaIndex (1,5,8),false,(657151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[553, 1, 589, 25, 599, 42, 7],⟨areaIndex (3,5,7),true,(251351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[554, 2, 590, 26, 597, 42, 7],⟨areaIndex (4,5,7),true,(8021/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[555, 3, 591, 27, 47, 10, 560],⟨areaIndex (5,7,8),true,(16559/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,4, false⟩,[3, 0, 30, 29, 588, 572, 570],⟨areaIndex (3,4,7),true,(65247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[509, 3, 575, 14, 614, 48, 612],⟨areaIndex (0,1,7),true,(155953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[510, 4, 576, 15, 510],⟨areaIndex (2,3,7),false,(562649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[552, 4, 577, 15, 552],⟨areaIndex (2,4,7),false,(32903/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[553, 5, 578, 16, 553],⟨areaIndex (4,5,7),false,(463463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[554, 6, 579, 17, 553, 550],⟨areaIndex (4,7,9),false,(572659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,4, false⟩,[555, 28, 17, 581, 563, 605],⟨areaIndex (0,4,8),false,(214087/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(214087/500000)⟩, ⟨areaIndex (4,7,9),false,(572659/1000000)⟩, ⟨areaIndex (4,5,7),false,(463463/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(32903/62500)⟩, ⟨areaIndex (2,3,7),false,(562649/1000000)⟩, ⟨areaIndex (0,1,7),true,(155953/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(65247/500000)⟩, ⟨areaIndex (5,7,8),true,(16559/125000)⟩, ⟨areaIndex (4,5,7),true,(8021/31250)⟩,
   ⟨areaIndex (3,5,7),true,(251351/1000000)⟩, ⟨areaIndex (1,5,8),false,(657151/1000000)⟩, ⟨areaIndex (2,7,9),true,(100667/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,3, false⟩,[556, 29, 18, 582, 588, 52],⟨areaIndex (2,3,8),true,(63251/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[557, 30, 19, 583, 13, 14],⟨areaIndex (3,4,8),false,(158599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[5, 28, 29, 584, 587, 578, 45],⟨areaIndex (3,8,9),true,(66449/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[24, 571, 0, 34, 33, 606, 602],⟨areaIndex (0,7,8),true,(53589/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[5, 571, 32, 30, 610, 607, 43],⟨areaIndex (0,5,8),true,(12189/125000)⟩⟩, .regular ⟨.polynomial 37,[1, 579],⟨areaIndex (0,1,3),true,(176757/250000)⟩⟩,
   .regular ⟨.polynomial 78,[2, 580],⟨areaIndex (0,2,3),true,(176757/250000)⟩⟩, .regular ⟨.polynomial 38,[3, 33],⟨areaIndex (0,2,4),true,(180209/250000)⟩⟩,
   .regular ⟨.polynomial 39,[582, 15],⟨areaIndex (1,3,5),true,(366161/500000)⟩⟩, .regular ⟨.polynomial 40,[583, 16],⟨areaIndex (2,3,5),true,(366161/500000)⟩⟩,
   .regular ⟨.polynomial 41,[36, 17],⟨areaIndex (2,4,5),true,(74613/100000)⟩⟩, .regular ⟨.polynomial 66,[16, 7, 48],⟨areaIndex (0,1,8),true,(189857/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(189857/500000)⟩, ⟨areaIndex (2,4,5),true,(74613/100000)⟩, ⟨areaIndex (2,3,5),true,(366161/500000)⟩,
   ⟨areaIndex (1,3,5),true,(366161/500000)⟩, ⟨areaIndex (0,2,4),true,(180209/250000)⟩, ⟨areaIndex (0,2,3),true,(176757/250000)⟩,
   ⟨areaIndex (0,1,3),true,(176757/250000)⟩, ⟨areaIndex (0,5,8),true,(12189/125000)⟩, ⟨areaIndex (0,7,8),true,(53589/500000)⟩,
   ⟨areaIndex (3,8,9),true,(66449/500000)⟩, ⟨areaIndex (3,4,8),false,(158599/1000000)⟩, ⟨areaIndex (2,3,8),true,(63251/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 67,[47, 8, 39],⟨areaIndex (0,2,8),true,(339219/1000000)⟩⟩, .regular ⟨.polynomial 43,[47, 45, 10],⟨areaIndex (0,3,9),true,(212719/500000)⟩⟩,
   .regular ⟨.polynomial 46,[13, 41, 588],⟨areaIndex (2,3,7),true,(339351/1000000)⟩⟩, .regular ⟨.polynomial 47,[596, 42, 22],⟨areaIndex (2,5,8),true,(345321/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[597, 27, 49],⟨areaIndex (2,5,9),true,(26903/62500)⟩⟩, .regular ⟨.polynomial 49,[48, 14, 585],⟨areaIndex (3,5,9),true,(216467/500000)⟩⟩,
   .regular ⟨.polynomial 50,[592, 15, 585],⟨areaIndex (3,7,9),true,(159449/500000)⟩⟩, .regular ⟨.polynomial 52,[607, 3, 9, 601, 575],⟨areaIndex (2,3,8),true,(63281/500000)⟩⟩,
   .regular ⟨.polynomial 53,[608, 3, 605, 9, 535],⟨areaIndex (2,4,9),true,(2114/15625)⟩⟩, .regular ⟨.polynomial 69,[639, 10, 627, 35, 580],⟨areaIndex (0,2,5),true,(9691/100000)⟩⟩,
   .regular ⟨.polynomial 76,[628, 55, 625, 38, 24],⟨areaIndex (0,5,9),true,(117777/1000000)⟩⟩, .regular ⟨.polynomial 10,[11, 605, 10, 613, 23],⟨areaIndex (1,2,8),true,(156153/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(156153/1000000)⟩, ⟨areaIndex (0,5,9),true,(117777/1000000)⟩, ⟨areaIndex (0,2,5),true,(9691/100000)⟩,
   ⟨areaIndex (2,4,9),true,(2114/15625)⟩, ⟨areaIndex (2,3,8),true,(63281/500000)⟩, ⟨areaIndex (3,7,9),true,(159449/500000)⟩,
   ⟨areaIndex (3,5,9),true,(216467/500000)⟩, ⟨areaIndex (2,5,9),true,(26903/62500)⟩, ⟨areaIndex (2,5,8),true,(345321/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(339351/1000000)⟩, ⟨areaIndex (0,3,9),true,(212719/500000)⟩, ⟨areaIndex (0,2,8),true,(339219/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 74,[616, 50, 614, 598, 22],⟨areaIndex (1,7,8),true,(29291/250000)⟩⟩, .regular ⟨.polynomial 56,[3, 47, 606, 19, 628, 40, 585],⟨areaIndex (0,2,7),true,(112359/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[56, 608, 600, 18, 22, 614, 29],⟨areaIndex (0,3,8),true,(11803/62500)⟩⟩, .regular ⟨.polynomial 77,[630, 6, 626, 16, 4, 46, 591],⟨areaIndex (5,7,9),true,(68267/500000)⟩⟩,
   .regular ⟨.polynomial 14,[23, 7, 596, 20, 5, 610, 584],⟨areaIndex (0,8,9),true,(104077/1000000)⟩⟩, .regular ⟨.polynomial 15,[38, 611, 36, 617, 603, 18, 32],⟨areaIndex (3,5,8),true,(103691/500000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 8, 629, 20, 16, 611, 584],⟨areaIndex (0,3,7),true,(102793/500000)⟩⟩, .regular ⟨.polynomial 71,[20, 605, 15, 37, 613, 40, 35],⟨areaIndex (4,5,8),true,(122481/500000)⟩⟩,
   .regular ⟨.polynomial 60,[14, 614, 15, 609, 617, 0, 547],⟨areaIndex (4,8,9),true,(28411/250000)⟩⟩, .regular ⟨.polynomial 62,[18, 601, 607, 16, 13, 5, 54],⟨areaIndex (2,7,8),true,(120523/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[622, 41, 613, 0, 23, 608, 549],⟨areaIndex (4,7,8),true,(26739/250000)⟩⟩, .regular ⟨.polynomial 64,[40, 31, 10],⟨areaIndex (0,1,8),true,(76059/200000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(76059/200000)⟩, ⟨areaIndex (4,7,8),true,(26739/250000)⟩, ⟨areaIndex (2,7,8),true,(120523/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(28411/250000)⟩, ⟨areaIndex (4,5,8),true,(122481/500000)⟩, ⟨areaIndex (0,3,7),true,(102793/500000)⟩,
   ⟨areaIndex (3,5,8),true,(103691/500000)⟩, ⟨areaIndex (0,8,9),true,(104077/1000000)⟩, ⟨areaIndex (5,7,9),true,(68267/500000)⟩,
   ⟨areaIndex (0,3,8),true,(11803/62500)⟩, ⟨areaIndex (0,2,7),true,(112359/1000000)⟩, ⟨areaIndex (1,7,8),true,(29291/250000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 26,[10, 635, 47],⟨areaIndex (0,2,9),true,(406693/1000000)⟩⟩, .regular ⟨.polynomial 79,[10, 8, 34],⟨areaIndex (0,3,9),true,(425823/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[14, 628, 620],⟨areaIndex (1,2,4),true,(342153/1000000)⟩⟩, .regular ⟨.polynomial 65,[631, 14, 613],⟨areaIndex (1,3,7),true,(75791/250000)⟩⟩,
   .regular ⟨.polynomial 72,[555, 597, 23],⟨areaIndex (3,5,9),false,(368063/500000)⟩⟩, .regular ⟨.polynomial 28,[21, 7, 615],⟨areaIndex (2,3,7),true,(68017/200000)⟩⟩,
   .regular ⟨.polynomial 29,[624, 8, 7],⟨areaIndex (2,4,7),true,(320479/1000000)⟩⟩, .regular ⟨.polynomial 31,[13, 40, 611],⟨areaIndex (3,5,9),true,(1354/3125)⟩⟩,
   .regular ⟨.polynomial 32,[12, 11, 612],⟨areaIndex (4,5,9),true,(225803/500000)⟩⟩, .support 33 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [6, 606] ⟨areaIndex (1,2,3),true,(10453/62500)⟩,
   .regular ⟨.polynomial 35,[0],⟨areaIndex (1,2,5),true,(10453/62500)⟩⟩, .regular ⟨.polynomial 73,[36],⟨areaIndex (2,3,4),false,(25387/100000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(25387/100000)⟩, ⟨areaIndex (1,2,5),true,(10453/62500)⟩, ⟨areaIndex (1,2,3),true,(10453/62500)⟩,
   ⟨areaIndex (4,5,9),true,(225803/500000)⟩, ⟨areaIndex (3,5,9),true,(1354/3125)⟩, ⟨areaIndex (2,4,7),true,(320479/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(68017/200000)⟩, ⟨areaIndex (3,5,9),false,(368063/500000)⟩, ⟨areaIndex (1,3,7),true,(75791/250000)⟩,
   ⟨areaIndex (1,2,4),true,(342153/1000000)⟩, ⟨areaIndex (0,3,9),true,(425823/1000000)⟩, ⟨areaIndex (0,2,9),true,(406693/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[614, 8, 17, 53, 11, 644, 633],⟨areaIndex (2,7,9),true,(201843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[612, 0, 648, 23, 658, 39, 5],⟨areaIndex (3,5,7),true,(251551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[613, 1, 649, 24, 656, 39, 5],⟨areaIndex (4,5,7),true,(256977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[566, 1, 632, 9, 4, 42],⟨areaIndex (1,5,7),true,(60737/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[608, 1, 633, 9, 608],⟨areaIndex (2,4,7),false,(526143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[0, 18, 19, 635, 638, 629, 34],⟨areaIndex (3,8,9),true,(132929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[13, 622, 0, 24, 23, 657, 653],⟨areaIndex (0,7,8),true,(107223/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(107223/1000000)⟩, ⟨areaIndex (3,8,9),true,(132929/1000000)⟩, ⟨areaIndex (2,4,7),false,(526143/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(60737/500000)⟩, ⟨areaIndex (4,5,7),true,(256977/1000000)⟩, ⟨areaIndex (3,5,7),true,(251551/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(201843/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(176757/250000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(76059/200000)⟩,
   ⟨areaIndex (0,2,3),true,(176757/250000)⟩, ⟨areaIndex (0,2,7),true,(112359/1000000)⟩, ⟨areaIndex (0,2,9),true,(406693/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(102793/500000)⟩, ⟨areaIndex (0,3,8),true,(11803/62500)⟩, ⟨areaIndex (0,3,9),true,(425823/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(107223/1000000)⟩, ⟨areaIndex (1,2,4),true,(342153/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(60737/500000)⟩, ⟨areaIndex (2,3,4),false,(25387/100000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(74613/100000)⟩, ⟨areaIndex (2,4,7),true,(320479/1000000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(159449/500000)⟩]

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
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hsub : exported.all (state50.contains) = true := by decide +kernel
  intro e he
  exact hb51 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppppmpmmStage1
