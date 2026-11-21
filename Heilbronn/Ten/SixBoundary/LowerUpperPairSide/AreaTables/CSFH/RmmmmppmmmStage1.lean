module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmmmmppmmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmppmmmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((47767/200000),(7689/10000)), ((122181/1000000),(201211/500000)), ((499537/1000000),(881459/1000000)), ((341563/500000),(907/1000)), ((162011/1000000),(744611/1000000)), ((341563/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((445309/1000000),(53213/62500)), ((75503/500000),(110919/200000)), ((115039/500000),(163067/250000)), ((46819/125000),(765979/1000000)), ((820941/1000000),(1)), ((30621/250000),(5413/10000))]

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
   Bracket.fact (1,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(367167100131/500000000000)⟩, ⟨areaIndex (3,5,9),false,(801168487/1000000000)⟩, ⟨areaIndex (2,8,9),false,(529202304977/1000000000000)⟩,
   ⟨areaIndex (2,4,9),false,(3415829119/5000000000)⟩, ⟨areaIndex (2,4,5),false,(24624205411/31250000000)⟩, ⟨areaIndex (2,3,5),false,(953543059/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(403299541/500000000)⟩, ⟨areaIndex (1,4,9),false,(21823511557/25000000000)⟩, ⟨areaIndex (1,4,5),false,(744611/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(988637167/1000000000)⟩, ⟨areaIndex (1,3,4),false,(42530504571/50000000000)⟩, ⟨areaIndex (1,2,4),false,(379639/500000)⟩,
   ⟨areaIndex (1,2,3),false,(344332573/500000000)⟩, ⟨areaIndex (0,4,7),false,(713460409839/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(196129/250000)⟩,
   ⟨areaIndex (0,2,9),false,(1638013447/2500000000)⟩, ⟨areaIndex (0,2,3),false,(8906294879/10000000000)⟩, ⟨areaIndex (0,1,9),false,(1852729011/2500000000)⟩,
   ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(167595733321/500000000000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(341563/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(1282692209/10000000000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (367167100131/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (801168487/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (529202304977/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (3415829119/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (24624205411/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (953543059/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (403299541/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (21823511557/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (744611/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (988637167/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (42530504571/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (379639/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (344332573/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false false
      [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8])] (713460409839/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (196129/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (1638013447/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8906294879/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (1852729011/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (167595733321/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (341563/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (1282692209/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 3 2 5 8 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 9 2 3 4 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 4 0 1 7 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 4 3 5 8 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 5 9 0 2 3 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 5 9 1 2 4 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 8 1 2 3 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 7 9 0 1 3 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 8 9 0 2 3 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,1,7,9)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,2,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,4,8,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,2,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,7,8,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (2,3,4,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,4,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,5,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (3,5,8,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (4,5,8,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def terms27 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,1,9) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,2,4) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,3,9) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (0,4,7) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (0,4,9) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (1,2,4) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,3,4) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,4,5) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,4,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (2,5,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (3,5,9) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (4,5,7) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 0 9 2 3 7 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (2,3,7,8)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (1,2,3) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (4,5,9) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 0 8 2 3 4 5

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 5 9 2 3 4 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,4,7,8)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (1,2,3,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (3,5,7) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 2 4 3 5 7 8

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 0 3 2 5 7 8

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (0,3,7,8)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (0,3,8,9)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (1,4,7,8)

def clause62 : Clause := [(relation62.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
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
   clause27_holds S hbox hs,
   clause28_holds S hbox hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[71, 49, 70, 53, 18],⟨areaIndex (1,2,5),true,(54263/500000)⟩⟩, .regular ⟨.polynomial 1,[69, 37, 68, 41, 7],⟨areaIndex (0,2,7),true,(22437/200000)⟩⟩,
   .regular ⟨.polynomial 2,[43, 38, 42, 39, 8],⟨areaIndex (2,5,7),true,(22437/200000)⟩⟩, .regular ⟨.polynomial 3,[67, 42, 66, 44, 19],⟨areaIndex (3,5,8),true,(101601/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[50, 38, 49, 39, 15],⟨areaIndex (4,8,9),true,(119177/1000000)⟩⟩, .regular ⟨.polynomial 5,[75, 34, 66, 54, 13],⟨areaIndex (0,3,5),true,(12117/125000)⟩⟩,
   .regular ⟨.polynomial 6,[64, 49, 60, 51, 23],⟨areaIndex (4,7,9),true,(61051/500000)⟩⟩, .regular ⟨.polynomial 7,[27, 75, 37, 1, 40, 70, 21],⟨areaIndex (2,5,8),true,(149817/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[50, 62, 44, 70, 48, 66, 23],⟨areaIndex (3,4,7),true,(118803/1000000)⟩⟩, .regular ⟨.polynomial 9,[52, 76, 63, 61, 78, 45, 12],⟨areaIndex (0,1,7),true,(113941/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 44, 30, 52, 36, 45, 14],⟨areaIndex (3,8,9),true,(101831/1000000)⟩⟩, .regular ⟨.polynomial 11,[79, 31, 50, 67, 74, 44, 12],⟨areaIndex (0,2,8),true,(36333/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(36333/250000)⟩, ⟨areaIndex (3,8,9),true,(101831/1000000)⟩, ⟨areaIndex (0,1,7),true,(113941/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(118803/1000000)⟩, ⟨areaIndex (2,5,8),true,(149817/1000000)⟩, ⟨areaIndex (4,7,9),true,(61051/500000)⟩,
   ⟨areaIndex (0,3,5),true,(12117/125000)⟩, ⟨areaIndex (4,8,9),true,(119177/1000000)⟩, ⟨areaIndex (3,5,8),true,(101601/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(22437/200000)⟩, ⟨areaIndex (0,2,7),true,(22437/200000)⟩, ⟨areaIndex (1,2,5),true,(54263/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[64, 32, 47, 56, 58, 45, 12],⟨areaIndex (1,2,8),true,(56559/500000)⟩⟩, .regular ⟨.polynomial 13,[66, 34, 62, 45, 12, 38, 18],⟨areaIndex (1,7,8),true,(104421/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[63, 68, 8, 57, 84, 38, 32],⟨areaIndex (5,7,9),true,(1231/12500)⟩⟩, .regular ⟨.polynomial 15,[83, 35, 9, 45, 81, 4, 20],⟨areaIndex (0,8,9),true,(5299/50000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 70, 59],⟨areaIndex (0,1,9),true,(299941/1000000)⟩⟩, .regular ⟨.polynomial 17,[5, 76, 52],⟨areaIndex (0,2,4),true,(82833/250000)⟩⟩,
   .regular ⟨.polynomial 18,[77, 2, 13],⟨areaIndex (0,4,9),true,(318157/1000000)⟩⟩, .regular ⟨.polynomial 19,[6, 65, 54],⟨areaIndex (1,2,4),true,(149559/500000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 63, 39],⟨areaIndex (1,8,9),true,(290421/1000000)⟩⟩, .regular ⟨.polynomial 21,[61, 57, 12],⟨areaIndex (2,3,4),true,(304803/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[57, 14, 45],⟨areaIndex (2,4,5),true,(335817/1000000)⟩⟩, .regular ⟨.polynomial 23,[59, 54, 16],⟨areaIndex (2,4,9),true,(154051/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(154051/500000)⟩, ⟨areaIndex (2,4,5),true,(335817/1000000)⟩, ⟨areaIndex (2,3,4),true,(304803/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(290421/1000000)⟩, ⟨areaIndex (1,2,4),true,(149559/500000)⟩, ⟨areaIndex (0,4,9),true,(318157/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(82833/250000)⟩, ⟨areaIndex (0,1,9),true,(299941/1000000)⟩, ⟨areaIndex (0,8,9),true,(5299/50000)⟩,
   ⟨areaIndex (5,7,9),true,(1231/12500)⟩, ⟨areaIndex (1,7,8),true,(104421/1000000)⟩, ⟨areaIndex (1,2,8),true,(56559/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[21, 55, 9],⟨areaIndex (2,5,9),true,(60733/200000)⟩⟩, .regular ⟨.polynomial 25,[21, 14, 45],⟨areaIndex (3,5,9),true,(18527/62500)⟩⟩,
   .regular ⟨.polynomial 26,[49, 21, 46],⟨areaIndex (4,5,9),true,(305177/1000000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,9),false,(664183/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,5),false,(345949/500000)⟩⟩, .regular ⟨.polynomial 28,[2],⟨areaIndex (2,5,9),false,(694823/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (4,5,9),false,(139267/200000)⟩⟩, .regular ⟨.polynomial 29,[84],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 30,[61],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 30,[74],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 31,[11],⟨areaIndex (2,3,4),false,(664183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[52, 78, 89, 25, 16, 80],⟨areaIndex (4,7,9),true,(15877/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(15877/125000)⟩, ⟨areaIndex (2,3,4),false,(664183/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (4,5,9),false,(139267/200000)⟩,
   ⟨areaIndex (2,5,9),false,(694823/1000000)⟩, ⟨areaIndex (2,4,5),false,(345949/500000)⟩, ⟨areaIndex (2,4,9),false,(664183/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(305177/1000000)⟩, ⟨areaIndex (3,5,9),true,(18527/62500)⟩, ⟨areaIndex (2,5,9),true,(60733/200000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[52, 75, 99, 24, 30, 77],⟨areaIndex (3,5,8),true,(51417/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[53, 76, 100, 25, 98, 14, 66],⟨areaIndex (4,5,8),true,(23671/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[53, 69, 92, 36, 103, 16, 65],⟨areaIndex (3,4,7),true,(128069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[54, 70, 93, 37, 96, 31, 59],⟨areaIndex (5,7,8),true,(12633/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[53, 62, 95, 99, 111, 20, 91],⟨areaIndex (1,2,8),true,(119867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[52, 76, 87, 0, 86, 17],⟨areaIndex (4,8,9),true,(61371/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[52, 70, 88, 89, 112, 36, 103],⟨areaIndex (0,5,8),true,(9343/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[50, 1, 22, 89, 55, 8, 81],⟨areaIndex (2,3,8),false,(119449/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[9, 5, 80, 84, 112, 26],⟨areaIndex (0,2,7),true,(8973/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[10, 6, 81, 85, 61, 110],⟨areaIndex (0,3,7),false,(124651/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[11, 7, 82, 86, 87, 23],⟨areaIndex (2,5,7),true,(36049/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 8, 83, 87, 14, 76],⟨areaIndex (3,5,7),false,(639979/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(639979/1000000)⟩, ⟨areaIndex (2,5,7),true,(36049/250000)⟩, ⟨areaIndex (0,3,7),false,(124651/200000)⟩,
   ⟨areaIndex (0,2,7),true,(8973/62500)⟩, ⟨areaIndex (2,3,8),false,(119449/200000)⟩, ⟨areaIndex (0,5,8),true,(9343/100000)⟩,
   ⟨areaIndex (4,8,9),true,(61371/500000)⟩, ⟨areaIndex (1,2,8),true,(119867/1000000)⟩, ⟨areaIndex (5,7,8),true,(12633/125000)⟩,
   ⟨areaIndex (3,4,7),true,(128069/1000000)⟩, ⟨areaIndex (4,5,8),true,(23671/200000)⟩, ⟨areaIndex (3,5,8),true,(51417/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 9, 84, 88, 19, 14],⟨areaIndex (4,5,7),false,(67623/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[5, 74, 81, 89, 115, 43, 6],⟨areaIndex (0,5,7),true,(93679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[20, 35, 81, 3, 121, 120, 33],⟨areaIndex (0,1,7),true,(67973/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[53, 70, 82, 83, 29, 79, 78],⟨areaIndex (3,4,7),true,(130221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[4, 12, 77, 15, 120, 118, 7],⟨areaIndex (0,2,8),true,(196033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 13, 75, 15, 33, 21, 104],⟨areaIndex (1,2,8),true,(163481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[5, 14, 76, 16, 81, 28, 78],⟨areaIndex (3,8,9),true,(127971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[24, 75, 13, 17, 115, 5, 109],⟨areaIndex (0,7,8),true,(117961/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 88],⟨areaIndex (0,2,3),true,(717811/1000000)⟩⟩, .regular ⟨.polynomial 33,[89, 17],⟨areaIndex (2,3,5),true,(350457/500000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 112, 101],⟨areaIndex (0,1,9),true,(160973/500000)⟩⟩, .regular ⟨.polynomial 35,[6, 118, 94],⟨areaIndex (0,2,4),true,(382033/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(382033/1000000)⟩, ⟨areaIndex (0,1,9),true,(160973/500000)⟩, ⟨areaIndex (2,3,5),true,(350457/500000)⟩,
   ⟨areaIndex (0,2,3),true,(717811/1000000)⟩, ⟨areaIndex (0,7,8),true,(117961/1000000)⟩, ⟨areaIndex (3,8,9),true,(127971/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(163481/1000000)⟩, ⟨areaIndex (0,2,8),true,(196033/1000000)⟩, ⟨areaIndex (3,4,7),true,(130221/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(67973/500000)⟩, ⟨areaIndex (0,5,7),true,(93679/1000000)⟩, ⟨areaIndex (4,5,7),false,(67623/125000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[123, 44, 5],⟨areaIndex (0,3,9),true,(326951/1000000)⟩⟩, .regular ⟨.polynomial 37,[120, 5, 83],⟨areaIndex (0,4,7),true,(303961/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[121, 46, 20],⟨areaIndex (0,4,9),true,(160861/500000)⟩⟩, .regular ⟨.polynomial 39,[9, 109, 98],⟨areaIndex (1,2,4),true,(349481/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[104, 100, 12],⟨areaIndex (2,3,4),true,(316221/1000000)⟩⟩, .regular ⟨.polynomial 41,[100, 57, 27],⟨areaIndex (2,4,5),true,(90293/250000)⟩⟩,
   .regular ⟨.polynomial 42,[102, 97, 30],⟨areaIndex (2,4,9),true,(39127/125000)⟩⟩, .regular ⟨.polynomial 43,[20, 98, 52],⟨areaIndex (2,5,9),true,(83919/250000)⟩⟩,
   .regular ⟨.polynomial 44,[31, 13, 88],⟨areaIndex (3,5,9),true,(64761/200000)⟩⟩, .regular ⟨.polynomial 45,[31, 91, 29],⟨areaIndex (4,5,7),true,(312419/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[13, 106, 10, 110, 35],⟨areaIndex (0,2,7),true,(154001/1000000)⟩⟩, .regular ⟨.polynomial 2,[13, 107, 111, 5, 36],⟨areaIndex (2,5,7),true,(29743/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(29743/200000)⟩, ⟨areaIndex (0,2,7),true,(154001/1000000)⟩, ⟨areaIndex (4,5,7),true,(312419/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(64761/200000)⟩, ⟨areaIndex (2,5,9),true,(83919/250000)⟩, ⟨areaIndex (2,4,9),true,(39127/125000)⟩,
   ⟨areaIndex (2,4,5),true,(90293/250000)⟩, ⟨areaIndex (2,3,4),true,(316221/1000000)⟩, ⟨areaIndex (1,2,4),true,(349481/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(160861/500000)⟩, ⟨areaIndex (0,4,7),true,(303961/1000000)⟩, ⟨areaIndex (0,3,9),true,(326951/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 3,[66, 111, 135, 14, 88],⟨areaIndex (3,5,8),true,(25889/250000)⟩⟩, .regular ⟨.polynomial 4,[119, 6, 118, 108, 84],⟨areaIndex (4,8,9),true,(7709/62500)⟩⟩,
   .regular ⟨.polynomial 46,[144, 16, 68, 42, 83],⟨areaIndex (0,2,5),true,(9329/100000)⟩⟩, .regular ⟨.polynomial 47,[0, 104, 136, 17, 46],⟨areaIndex (0,3,5),true,(106751/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[13, 119, 130, 121, 93],⟨areaIndex (4,7,9),true,(127463/1000000)⟩⟩, .regular ⟨.polynomial 7,[97, 20, 107, 1, 9, 140, 91],⟨areaIndex (2,5,8),true,(162849/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[13, 132, 114, 17, 118, 15, 93],⟨areaIndex (3,4,7),true,(136957/1000000)⟩⟩, .regular ⟨.polynomial 48,[119, 63, 111, 18, 118, 133, 94],⟨areaIndex (3,7,8),true,(101051/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[123, 20, 134, 16, 21, 116, 52],⟨areaIndex (0,1,7),true,(147507/1000000)⟩⟩, .regular ⟨.polynomial 10,[8, 14, 101, 16, 12, 116, 52],⟨areaIndex (3,8,9),true,(33219/250000)⟩⟩,
   .regular ⟨.polynomial 13,[135, 42, 131, 114, 50, 2, 49],⟨areaIndex (1,7,8),true,(16527/125000)⟩⟩, .regular ⟨.polynomial 14,[132, 137, 7, 126, 153, 107, 101],⟨areaIndex (5,7,9),true,(99587/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(99587/1000000)⟩, ⟨areaIndex (1,7,8),true,(16527/125000)⟩, ⟨areaIndex (3,8,9),true,(33219/250000)⟩,
   ⟨areaIndex (0,1,7),true,(147507/1000000)⟩, ⟨areaIndex (3,7,8),true,(101051/1000000)⟩, ⟨areaIndex (3,4,7),true,(136957/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(162849/1000000)⟩, ⟨areaIndex (4,7,9),true,(127463/1000000)⟩, ⟨areaIndex (0,3,5),true,(106751/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(9329/100000)⟩, ⟨areaIndex (4,8,9),true,(7709/62500)⟩, ⟨areaIndex (3,5,8),true,(25889/250000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 15,[27, 104, 8, 114, 9, 2, 51],⟨areaIndex (0,8,9),true,(24021/200000)⟩⟩, .regular ⟨.polynomial 16,[4, 139, 128],⟨areaIndex (0,1,9),true,(333507/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[145, 1, 12],⟨areaIndex (0,4,9),true,(336449/1000000)⟩⟩, .regular ⟨.polynomial 20,[4, 130, 106],⟨areaIndex (1,8,9),true,(39777/125000)⟩⟩,
   .regular ⟨.polynomial 21,[128, 124, 9],⟨areaIndex (2,3,4),true,(322957/1000000)⟩⟩, .regular ⟨.polynomial 49,[129, 121, 9],⟨areaIndex (2,3,8),true,(287051/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[125, 12, 52],⟨areaIndex (2,4,5),true,(93551/250000)⟩⟩, .regular ⟨.polynomial 23,[127, 122, 14],⟨areaIndex (2,4,9),true,(313463/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[20, 123, 8],⟨areaIndex (2,5,9),true,(170651/500000)⟩⟩, .regular ⟨.polynomial 25,[20, 11, 113],⟨areaIndex (3,5,9),true,(41179/125000)⟩⟩,
   .regular ⟨.polynomial 26,[56, 20, 114],⟨areaIndex (4,5,9),true,(334699/1000000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,9),false,(156449/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(156449/250000)⟩, ⟨areaIndex (4,5,9),true,(334699/1000000)⟩, ⟨areaIndex (3,5,9),true,(41179/125000)⟩,
   ⟨areaIndex (2,5,9),true,(170651/500000)⟩, ⟨areaIndex (2,4,9),true,(313463/1000000)⟩, ⟨areaIndex (2,4,5),true,(93551/250000)⟩,
   ⟨areaIndex (2,3,8),true,(287051/1000000)⟩, ⟨areaIndex (2,3,4),true,(322957/1000000)⟩, ⟨areaIndex (1,8,9),true,(39777/125000)⟩,
   ⟨areaIndex (0,4,9),true,(336449/1000000)⟩, ⟨areaIndex (0,1,9),true,(333507/1000000)⟩, ⟨areaIndex (0,8,9),true,(24021/200000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 28,[1],⟨areaIndex (2,5,9),false,(665301/1000000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (4,5,9),false,(329349/500000)⟩⟩,
   .regular ⟨.polynomial 30,[40],⟨areaIndex (3,4,5),false,(149543/500000)⟩⟩, .regular ⟨.polynomial 31,[10],⟨areaIndex (2,4,5),false,(677043/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[9],⟨areaIndex (2,3,4),false,(156449/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[118, 144, 155, 20, 14, 146],⟨areaIndex (4,7,9),true,(129311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[118, 12, 165, 49, 26, 44],⟨areaIndex (3,5,8),true,(21519/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[118, 134, 157, 32, 60, 25, 123],⟨areaIndex (5,7,8),true,(4119/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[58, 24, 48, 167, 165, 133, 34],⟨areaIndex (4,5,8),true,(6287/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[116, 140, 151, 51, 150, 13],⟨areaIndex (4,8,9),true,(61699/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[116, 134, 152, 153, 176, 30, 167],⟨areaIndex (0,5,8),true,(94503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[114, 1, 19, 153, 119, 6, 145],⟨areaIndex (2,3,8),false,(72809/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(72809/125000)⟩, ⟨areaIndex (0,5,8),true,(94503/1000000)⟩, ⟨areaIndex (4,8,9),true,(61699/500000)⟩,
   ⟨areaIndex (4,5,8),true,(6287/50000)⟩, ⟨areaIndex (5,7,8),true,(4119/40000)⟩, ⟨areaIndex (3,5,8),true,(21519/200000)⟩,
   ⟨areaIndex (4,7,9),true,(129311/1000000)⟩, ⟨areaIndex (2,3,4),false,(156449/250000)⟩, ⟨areaIndex (2,4,5),false,(677043/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(149543/500000)⟩, ⟨areaIndex (4,5,9),false,(329349/500000)⟩, ⟨areaIndex (2,5,9),false,(665301/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 29, 144, 148, 51, 48],⟨areaIndex (0,2,7),true,(20431/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[8, 30, 145, 149, 125, 174],⟨areaIndex (0,3,7),false,(303427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[9, 31, 146, 150, 163, 46],⟨areaIndex (1,2,7),true,(93399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[10, 32, 147, 151, 53, 20],⟨areaIndex (2,5,7),true,(79887/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 33, 148, 152, 79, 141],⟨areaIndex (3,5,7),false,(1559/2500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 34, 149, 153, 13, 14],⟨areaIndex (4,5,7),false,(520259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[6, 34, 146, 154, 39, 38, 7],⟨areaIndex (0,5,7),true,(5977/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[18, 31, 146, 3, 186, 185, 29],⟨areaIndex (0,1,7),true,(75379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 12, 36, 13, 59, 41, 7],⟨areaIndex (0,2,8),true,(104261/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 13, 139, 12, 53, 85, 6],⟨areaIndex (1,2,8),true,(88631/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 14, 140, 13, 145, 24, 142],⟨areaIndex (3,8,9),true,(135263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[21, 139, 13, 14, 57, 4, 173],⟨areaIndex (0,7,8),true,(61639/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(61639/500000)⟩, ⟨areaIndex (3,8,9),true,(135263/1000000)⟩, ⟨areaIndex (1,2,8),true,(88631/500000)⟩,
   ⟨areaIndex (0,2,8),true,(104261/500000)⟩, ⟨areaIndex (0,1,7),true,(75379/500000)⟩, ⟨areaIndex (0,5,7),true,(5977/62500)⟩,
   ⟨areaIndex (4,5,7),false,(520259/1000000)⟩, ⟨areaIndex (3,5,7),false,(1559/2500)⟩, ⟨areaIndex (2,5,7),true,(79887/500000)⟩,
   ⟨areaIndex (1,2,7),true,(93399/1000000)⟩, ⟨areaIndex (0,3,7),false,(303427/500000)⟩, ⟨areaIndex (0,2,7),true,(20431/125000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 32,[0, 152],⟨areaIndex (0,2,3),true,(90391/125000)⟩⟩, .regular ⟨.polynomial 33,[153, 17],⟨areaIndex (2,3,5),true,(28113/40000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 176, 165],⟨areaIndex (0,1,9),true,(168379/500000)⟩⟩, .regular ⟨.polynomial 35,[6, 182, 158],⟨areaIndex (0,2,4),true,(197261/500000)⟩⟩,
   .regular ⟨.polynomial 36,[187, 39, 5],⟨areaIndex (0,3,9),true,(21773/62500)⟩⟩, .regular ⟨.polynomial 38,[184, 40, 19],⟨areaIndex (0,4,9),true,(336503/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[15, 174, 166],⟨areaIndex (1,2,3),true,(279399/1000000)⟩⟩, .regular ⟨.polynomial 39,[9, 173, 162],⟨areaIndex (1,2,4),true,(181631/500000)⟩⟩,
   .regular ⟨.polynomial 41,[163, 50, 23],⟨areaIndex (2,4,5),true,(381589/1000000)⟩⟩, .regular ⟨.polynomial 42,[165, 160, 27],⟨areaIndex (2,4,9),true,(315311/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[18, 161, 46],⟨areaIndex (2,5,9),true,(352361/1000000)⟩⟩, .regular ⟨.polynomial 44,[28, 12, 151],⟨areaIndex (3,5,9),true,(167929/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(167929/500000)⟩, ⟨areaIndex (2,5,9),true,(352361/1000000)⟩, ⟨areaIndex (2,4,9),true,(315311/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(381589/1000000)⟩, ⟨areaIndex (1,2,4),true,(181631/500000)⟩, ⟨areaIndex (1,2,3),true,(279399/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(336503/1000000)⟩, ⟨areaIndex (0,3,9),true,(21773/62500)⟩, ⟨areaIndex (0,2,4),true,(197261/500000)⟩,
   ⟨areaIndex (0,1,9),true,(168379/500000)⟩, ⟨areaIndex (2,3,5),true,(28113/40000)⟩, ⟨areaIndex (0,2,3),true,(90391/125000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 45,[27, 154, 28],⟨areaIndex (4,5,7),true,(64343/200000)⟩⟩, .regular ⟨.polynomial 51,[28, 27, 153],⟨areaIndex (4,5,9),true,(171069/500000)⟩⟩,
   .regular ⟨.polynomial 1,[13, 170, 10, 174, 33],⟨areaIndex (0,2,7),true,(83047/500000)⟩⟩, .regular ⟨.polynomial 52,[8, 171, 7, 175, 34],⟨areaIndex (1,2,7),true,(47753/500000)⟩⟩,
   .regular ⟨.polynomial 2,[14, 172, 176, 7, 35],⟨areaIndex (2,5,7),true,(32231/200000)⟩⟩, .regular ⟨.polynomial 3,[61, 47, 200, 15, 153],⟨areaIndex (3,5,8),true,(21559/200000)⟩⟩,
   .regular ⟨.polynomial 4,[184, 8, 183, 173, 149],⟨areaIndex (4,8,9),true,(989/8000)⟩⟩, .regular ⟨.polynomial 46,[209, 17, 63, 107, 148],⟨areaIndex (0,2,5),true,(96239/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 169, 201, 18, 40],⟨areaIndex (0,3,5),true,(109761/1000000)⟩⟩, .regular ⟨.polynomial 6,[15, 184, 195, 186, 158],⟨areaIndex (4,7,9),true,(64659/500000)⟩⟩,
   .regular ⟨.polynomial 7,[162, 21, 172, 1, 11, 205, 156],⟨areaIndex (2,5,8),true,(166527/1000000)⟩⟩, .regular ⟨.polynomial 53,[54, 36, 172, 26, 14, 206, 110],⟨areaIndex (0,4,8),true,(94157/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(94157/1000000)⟩, ⟨areaIndex (2,5,8),true,(166527/1000000)⟩, ⟨areaIndex (4,7,9),true,(64659/500000)⟩,
   ⟨areaIndex (0,3,5),true,(109761/1000000)⟩, ⟨areaIndex (0,2,5),true,(96239/1000000)⟩, ⟨areaIndex (4,8,9),true,(989/8000)⟩,
   ⟨areaIndex (3,5,8),true,(21559/200000)⟩, ⟨areaIndex (2,5,7),true,(32231/200000)⟩, ⟨areaIndex (1,2,7),true,(47753/500000)⟩,
   ⟨areaIndex (0,2,7),true,(83047/500000)⟩, ⟨areaIndex (4,5,9),true,(171069/500000)⟩, ⟨areaIndex (4,5,7),true,(64343/200000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 48,[184, 59, 176, 19, 54, 198, 159],⟨areaIndex (3,7,8),true,(107239/1000000)⟩⟩, .regular ⟨.polynomial 9,[188, 21, 199, 17, 22, 181, 49],⟨areaIndex (0,1,7),true,(8133/50000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 16, 166, 57, 14, 181, 46],⟨areaIndex (3,8,9),true,(70349/500000)⟩⟩, .regular ⟨.polynomial 54,[58, 63, 183, 15, 187, 13, 50],⟨areaIndex (3,4,7),true,(143117/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[21, 44, 197, 180, 116, 3, 115],⟨areaIndex (1,7,8),true,(134753/1000000)⟩⟩, .regular ⟨.polynomial 14,[198, 203, 8, 192, 219, 173, 167],⟨areaIndex (5,7,9),true,(99927/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[29, 170, 9, 180, 10, 3, 117],⟨areaIndex (0,8,9),true,(61419/500000)⟩⟩, .regular ⟨.polynomial 16,[5, 205, 194],⟨areaIndex (0,1,9),true,(17433/50000)⟩⟩,
   .regular ⟨.polynomial 17,[35, 8, 187],⟨areaIndex (0,2,4),true,(395679/1000000)⟩⟩, .regular ⟨.polynomial 55,[9, 33, 175],⟨areaIndex (0,4,7),true,(62087/200000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 3, 15],⟨areaIndex (0,4,9),true,(17031/50000)⟩⟩, .regular ⟨.polynomial 56,[19, 203, 195],⟨areaIndex (1,2,3),true,(140753/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(140753/500000)⟩, ⟨areaIndex (0,4,9),true,(17031/50000)⟩, ⟨areaIndex (0,4,7),true,(62087/200000)⟩,
   ⟨areaIndex (0,2,4),true,(395679/1000000)⟩, ⟨areaIndex (0,1,9),true,(17433/50000)⟩, ⟨areaIndex (0,8,9),true,(61419/500000)⟩,
   ⟨areaIndex (5,7,9),true,(99927/1000000)⟩, ⟨areaIndex (1,7,8),true,(134753/1000000)⟩, ⟨areaIndex (3,4,7),true,(143117/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(70349/500000)⟩, ⟨areaIndex (0,1,7),true,(8133/50000)⟩, ⟨areaIndex (3,7,8),true,(107239/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 20,[7, 199, 175],⟨areaIndex (1,8,9),true,(320753/1000000)⟩⟩, .regular ⟨.polynomial 21,[197, 193, 9],⟨areaIndex (2,3,4),true,(329117/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[198, 190, 13],⟨areaIndex (2,3,8),true,(293239/1000000)⟩⟩, .regular ⟨.polynomial 22,[194, 16, 54],⟨areaIndex (2,4,5),true,(385267/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[196, 191, 18],⟨areaIndex (2,4,9),true,(157659/500000)⟩⟩, .regular ⟨.polynomial 24,[24, 192, 11],⟨areaIndex (2,5,9),true,(177041/500000)⟩⟩,
   .regular ⟨.polynomial 26,[57, 23, 182],⟨areaIndex (4,5,9),true,(68473/200000)⟩⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (2,4,9),false,(614733/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (2,5,9),false,(131527/200000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (4,5,9),false,(322959/500000)⟩⟩,
   .regular ⟨.polynomial 29,[10],⟨areaIndex (1,2,5),true,(140753/500000)⟩⟩, .regular ⟨.polynomial 30,[45],⟨areaIndex (3,4,5),false,(11887/40000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(11887/40000)⟩, ⟨areaIndex (1,2,5),true,(140753/500000)⟩, ⟨areaIndex (4,5,9),false,(322959/500000)⟩,
   ⟨areaIndex (2,5,9),false,(131527/200000)⟩, ⟨areaIndex (2,4,9),false,(614733/1000000)⟩, ⟨areaIndex (4,5,9),true,(68473/200000)⟩,
   ⟨areaIndex (2,5,9),true,(177041/500000)⟩, ⟨areaIndex (2,4,9),true,(157659/500000)⟩, ⟨areaIndex (2,4,5),true,(385267/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(293239/1000000)⟩, ⟨areaIndex (2,3,4),true,(329117/1000000)⟩, ⟨areaIndex (1,8,9),true,(320753/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 31,[10],⟨areaIndex (2,4,5),false,(670883/1000000)⟩⟩, .regular ⟨.polynomial 31,[9],⟨areaIndex (2,3,4),false,(614733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[187, 213, 224, 24, 15, 215],⟨areaIndex (4,7,9),true,(25967/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[187, 12, 234, 54, 30, 49],⟨areaIndex (3,5,8),true,(13691/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[187, 203, 226, 37, 65, 29, 192],⟨areaIndex (5,7,8),true,(103649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[63, 28, 53, 236, 234, 202, 40],⟨areaIndex (4,5,8),true,(2561/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[185, 209, 220, 56, 219, 13],⟨areaIndex (4,8,9),true,(61813/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[185, 203, 221, 222, 245, 34, 236],⟨areaIndex (0,5,8),true,(5927/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[183, 1, 19, 222, 188, 6, 214],⟨areaIndex (2,3,8),false,(36139/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 29, 213, 217, 56, 24],⟨areaIndex (0,2,7),true,(84629/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[8, 30, 214, 218, 194, 243],⟨areaIndex (0,3,7),false,(601747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[9, 31, 215, 219, 23, 51],⟨areaIndex (1,2,7),true,(97543/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(97543/1000000)⟩, ⟨areaIndex (0,3,7),false,(601747/1000000)⟩, ⟨areaIndex (0,2,7),true,(84629/500000)⟩,
   ⟨areaIndex (2,3,8),false,(36139/62500)⟩, ⟨areaIndex (0,5,8),true,(5927/62500)⟩, ⟨areaIndex (4,8,9),true,(61813/500000)⟩,
   ⟨areaIndex (4,5,8),true,(2561/20000)⟩, ⟨areaIndex (5,7,8),true,(103649/1000000)⟩, ⟨areaIndex (3,5,8),true,(13691/125000)⟩,
   ⟨areaIndex (4,7,9),true,(25967/200000)⟩, ⟨areaIndex (2,3,4),false,(614733/1000000)⟩, ⟨areaIndex (2,4,5),false,(670883/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[10, 32, 216, 220, 58, 20],⟨areaIndex (2,5,7),true,(41153/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 33, 217, 221, 148, 210],⟨areaIndex (3,5,7),false,(1237/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 34, 218, 222, 13, 14],⟨areaIndex (4,5,7),false,(128213/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[6, 38, 215, 223, 43, 42, 7],⟨areaIndex (0,5,7),true,(48747/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 11, 39, 12, 63, 44, 6],⟨areaIndex (0,2,8),true,(13389/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 12, 207, 11, 57, 18, 5],⟨areaIndex (1,2,8),true,(36921/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[20, 206, 11, 12, 32, 2, 240],⟨areaIndex (0,7,8),true,(62583/500000)⟩⟩, .regular ⟨.polynomial 32,[0, 219],⟨areaIndex (0,2,3),true,(90627/125000)⟩⟩,
   .regular ⟨.polynomial 33,[220, 15],⟨areaIndex (2,3,5),true,(703499/1000000)⟩⟩, .regular ⟨.polynomial 35,[4, 45, 224],⟨areaIndex (0,2,4),true,(401381/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[10, 238, 230],⟨areaIndex (1,2,3),true,(283543/1000000)⟩⟩, .regular ⟨.polynomial 39,[5, 237, 226],⟨areaIndex (1,2,4),true,(74121/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(74121/200000)⟩, ⟨areaIndex (1,2,3),true,(283543/1000000)⟩, ⟨areaIndex (0,2,4),true,(401381/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(703499/1000000)⟩, ⟨areaIndex (0,2,3),true,(90627/125000)⟩, ⟨areaIndex (0,7,8),true,(62583/500000)⟩,
   ⟨areaIndex (1,2,8),true,(36921/200000)⟩, ⟨areaIndex (0,2,8),true,(13389/62500)⟩, ⟨areaIndex (0,5,7),true,(48747/500000)⟩,
   ⟨areaIndex (4,5,7),false,(128213/250000)⟩, ⟨areaIndex (3,5,7),false,(1237/2000)⟩, ⟨areaIndex (2,5,7),true,(41153/250000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 41,[227, 49, 18],⟨areaIndex (2,4,5),true,(387577/1000000)⟩⟩, .regular ⟨.polynomial 42,[229, 224, 22],⟨areaIndex (2,4,9),true,(63167/200000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 225, 44],⟨areaIndex (2,5,9),true,(357539/1000000)⟩⟩, .regular ⟨.polynomial 57,[23, 50, 22],⟨areaIndex (3,5,7),true,(10013/31250)⟩⟩,
   .regular ⟨.polynomial 44,[24, 49, 216],⟨areaIndex (3,5,9),true,(171613/500000)⟩⟩, .regular ⟨.polynomial 45,[23, 219, 24],⟨areaIndex (4,5,7),true,(324699/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[24, 23, 218],⟨areaIndex (4,5,9),true,(86169/250000)⟩⟩, .regular ⟨.polynomial 1,[11, 235, 9, 239, 29],⟨areaIndex (0,2,7),true,(170407/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[9, 236, 8, 240, 30],⟨areaIndex (1,2,7),true,(49481/500000)⟩⟩, .regular ⟨.polynomial 2,[12, 237, 241, 8, 31],⟨areaIndex (2,5,7),true,(165063/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[61, 43, 265, 13, 218],⟨areaIndex (3,5,8),true,(54799/500000)⟩⟩, .regular ⟨.polynomial 4,[249, 9, 248, 238, 214],⟨areaIndex (4,8,9),true,(123689/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(123689/1000000)⟩, ⟨areaIndex (3,5,8),true,(54799/500000)⟩, ⟨areaIndex (2,5,7),true,(165063/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(49481/500000)⟩, ⟨areaIndex (0,2,7),true,(170407/1000000)⟩, ⟨areaIndex (4,5,9),true,(86169/250000)⟩,
   ⟨areaIndex (4,5,7),true,(324699/1000000)⟩, ⟨areaIndex (3,5,9),true,(171613/500000)⟩, ⟨areaIndex (3,5,7),true,(10013/31250)⟩,
   ⟨areaIndex (2,5,9),true,(357539/1000000)⟩, ⟨areaIndex (2,4,9),true,(63167/200000)⟩, ⟨areaIndex (2,4,5),true,(387577/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 46,[274, 15, 63, 37, 213],⟨areaIndex (0,2,5),true,(9743/100000)⟩⟩, .regular ⟨.polynomial 47,[0, 234, 266, 16, 36],⟨areaIndex (0,3,5),true,(111027/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[226, 18, 236, 0, 11, 269, 220],⟨areaIndex (2,5,8),true,(33563/200000)⟩⟩, .regular ⟨.polynomial 53,[49, 31, 236, 22, 14, 270, 174],⟨areaIndex (0,4,8),true,(96117/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[251, 18, 262, 16, 56, 244, 44],⟨areaIndex (0,1,7),true,(169537/1000000)⟩⟩, .regular ⟨.polynomial 58,[13, 244, 36, 51, 6, 245, 40],⟨areaIndex (3,7,8),true,(110457/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 16, 230, 52, 13, 245, 41],⟨areaIndex (3,8,9),true,(72399/500000)⟩⟩, .regular ⟨.polynomial 54,[53, 61, 247, 14, 251, 12, 46],⟨areaIndex (3,4,7),true,(147289/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[21, 39, 261, 244, 45, 2, 179],⟨areaIndex (1,7,8),true,(136729/1000000)⟩⟩, .regular ⟨.polynomial 14,[262, 267, 7, 256, 283, 237, 231],⟨areaIndex (5,7,9),true,(10007/100000)⟩⟩,
   .regular ⟨.polynomial 15,[26, 234, 8, 244, 9, 3, 181],⟨areaIndex (0,8,9),true,(124047/1000000)⟩⟩, .regular ⟨.polynomial 16,[6, 269, 258],⟨areaIndex (0,1,9),true,(355537/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(355537/1000000)⟩, ⟨areaIndex (0,8,9),true,(124047/1000000)⟩, ⟨areaIndex (5,7,9),true,(10007/100000)⟩,
   ⟨areaIndex (1,7,8),true,(136729/1000000)⟩, ⟨areaIndex (3,4,7),true,(147289/1000000)⟩, ⟨areaIndex (3,8,9),true,(72399/500000)⟩,
   ⟨areaIndex (3,7,8),true,(110457/1000000)⟩, ⟨areaIndex (0,1,7),true,(169537/1000000)⟩, ⟨areaIndex (0,4,8),true,(96117/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(33563/200000)⟩, ⟨areaIndex (0,3,5),true,(111027/1000000)⟩, ⟨areaIndex (0,2,5),true,(9743/100000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 17,[31, 8, 251],⟨areaIndex (0,2,4),true,(403341/1000000)⟩⟩, .regular ⟨.polynomial 55,[9, 30, 239],⟨areaIndex (0,4,7),true,(314283/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 3, 14],⟨areaIndex (0,4,9),true,(343853/1000000)⟩⟩, .regular ⟨.polynomial 56,[18, 267, 259],⟨areaIndex (1,2,3),true,(142481/500000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 263, 239],⟨areaIndex (1,8,9),true,(322729/1000000)⟩⟩, .regular ⟨.polynomial 21,[261, 257, 9],⟨areaIndex (2,3,4),true,(333289/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[262, 254, 12],⟨areaIndex (2,3,8),true,(296457/1000000)⟩⟩, .regular ⟨.polynomial 22,[258, 16, 49],⟨areaIndex (2,4,5),true,(77773/200000)⟩⟩,
   .regular ⟨.polynomial 24,[22, 255, 10],⟨areaIndex (2,5,9),true,(358133/1000000)⟩⟩, .regular ⟨.polynomial 26,[51, 21, 245],⟨areaIndex (4,5,9),true,(344739/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[2],⟨areaIndex (2,4,9),false,(122227/200000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (2,5,9),false,(655261/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(655261/1000000)⟩, ⟨areaIndex (2,4,9),false,(122227/200000)⟩, ⟨areaIndex (4,5,9),true,(344739/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(358133/1000000)⟩, ⟨areaIndex (2,4,5),true,(77773/200000)⟩, ⟨areaIndex (2,3,8),true,(296457/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(333289/1000000)⟩, ⟨areaIndex (1,8,9),true,(322729/1000000)⟩, ⟨areaIndex (1,2,3),true,(142481/500000)⟩,
   ⟨areaIndex (0,4,9),true,(343853/1000000)⟩, ⟨areaIndex (0,4,7),true,(314283/1000000)⟩, ⟨areaIndex (0,2,4),true,(403341/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 28,[3],⟨areaIndex (4,5,9),false,(641867/1000000)⟩⟩, .regular ⟨.polynomial 29,[9],⟨areaIndex (1,2,5),true,(142481/500000)⟩⟩,
   .regular ⟨.polynomial 30,[41],⟨areaIndex (3,4,5),false,(296501/1000000)⟩⟩, .regular ⟨.polynomial 31,[9],⟨areaIndex (2,4,5),false,(666711/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[8],⟨areaIndex (2,3,4),false,(122227/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[250, 276, 287, 24, 14, 278],⟨areaIndex (4,7,9),true,(407/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[250, 11, 297, 49, 28, 45],⟨areaIndex (3,5,8),true,(6901/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[250, 266, 289, 35, 59, 28, 255],⟨areaIndex (5,7,8),true,(103879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[57, 26, 49, 299, 297, 265, 38],⟨areaIndex (4,5,8),true,(128809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[247, 265, 283, 284, 307, 31, 298],⟨areaIndex (0,5,8),true,(9497/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[245, 34, 17, 284, 250, 5, 276],⟨areaIndex (2,3,8),false,(576727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[6, 27, 275, 279, 51, 22],⟨areaIndex (0,2,7),true,(42927/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(42927/250000)⟩, ⟨areaIndex (2,3,8),false,(576727/1000000)⟩, ⟨areaIndex (0,5,8),true,(9497/100000)⟩,
   ⟨areaIndex (4,5,8),true,(128809/1000000)⟩, ⟨areaIndex (5,7,8),true,(103879/1000000)⟩, ⟨areaIndex (3,5,8),true,(6901/62500)⟩,
   ⟨areaIndex (4,7,9),true,(407/3125)⟩, ⟨areaIndex (2,3,4),false,(122227/200000)⟩, ⟨areaIndex (2,4,5),false,(666711/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(296501/1000000)⟩, ⟨areaIndex (1,2,5),true,(142481/500000)⟩, ⟨areaIndex (4,5,9),false,(641867/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[7, 28, 276, 280, 256, 305],⟨areaIndex (0,3,7),false,(300023/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[8, 29, 277, 281, 21, 49],⟨areaIndex (1,2,7),true,(99761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 30, 278, 282, 209, 271],⟨areaIndex (3,5,7),false,(616801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 31, 279, 283, 11, 12],⟨areaIndex (4,5,7),false,(508917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[5, 34, 276, 284, 39, 38, 6],⟨areaIndex (0,5,7),true,(9803/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 9, 35, 10, 57, 40, 5],⟨areaIndex (0,2,8),true,(108211/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 10, 268, 9, 54, 16, 4],⟨areaIndex (1,2,8),true,(23611/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[18, 267, 43, 10, 29, 2, 301],⟨areaIndex (0,7,8),true,(12603/100000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 280],⟨areaIndex (0,2,3),true,(18147/25000)⟩⟩, .regular ⟨.polynomial 33,[281, 13],⟨areaIndex (2,3,5),true,(703729/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 42, 285],⟨areaIndex (0,2,4),true,(405539/1000000)⟩⟩, .regular ⟨.polynomial 50,[9, 299, 291],⟨areaIndex (1,2,3),true,(285761/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(285761/1000000)⟩, ⟨areaIndex (0,2,4),true,(405539/1000000)⟩, ⟨areaIndex (2,3,5),true,(703729/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(18147/25000)⟩, ⟨areaIndex (0,7,8),true,(12603/100000)⟩, ⟨areaIndex (1,2,8),true,(23611/125000)⟩,
   ⟨areaIndex (0,2,8),true,(108211/500000)⟩, ⟨areaIndex (0,5,7),true,(9803/100000)⟩, ⟨areaIndex (4,5,7),false,(508917/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(616801/1000000)⟩, ⟨areaIndex (1,2,7),true,(99761/1000000)⟩, ⟨areaIndex (0,3,7),false,(300023/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 39,[5, 298, 287],⟨areaIndex (1,2,4),true,(46861/125000)⟩⟩, .regular ⟨.polynomial 41,[288, 46, 16],⟨areaIndex (2,4,5),true,(48703/125000)⟩⟩,
   .regular ⟨.polynomial 42,[290, 285, 20],⟨areaIndex (2,4,9),true,(3953/12500)⟩⟩, .regular ⟨.polynomial 57,[20, 45, 19],⟨areaIndex (3,5,7),true,(20297/62500)⟩⟩,
   .regular ⟨.polynomial 44,[21, 45, 276],⟨areaIndex (3,5,9),true,(174107/500000)⟩⟩, .regular ⟨.polynomial 45,[20, 279, 21],⟨areaIndex (4,5,7),true,(40711/125000)⟩⟩,
   .regular ⟨.polynomial 51,[21, 54, 278],⟨areaIndex (4,5,9),true,(172749/500000)⟩⟩, .regular ⟨.polynomial 1,[10, 295, 8, 299, 26],⟨areaIndex (0,2,7),true,(86087/500000)⟩⟩,
   .regular ⟨.polynomial 52,[8, 296, 7, 300, 27],⟨areaIndex (1,2,7),true,(50267/500000)⟩⟩, .regular ⟨.polynomial 2,[11, 297, 301, 7, 28],⟨areaIndex (2,5,7),true,(166381/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[56, 39, 325, 12, 278],⟨areaIndex (3,5,8),true,(2761/25000)⟩⟩, .regular ⟨.polynomial 4,[309, 8, 308, 298, 274],⟨areaIndex (4,8,9),true,(123739/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(123739/1000000)⟩, ⟨areaIndex (3,5,8),true,(2761/25000)⟩, ⟨areaIndex (2,5,7),true,(166381/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(50267/500000)⟩, ⟨areaIndex (0,2,7),true,(86087/500000)⟩, ⟨areaIndex (4,5,9),true,(172749/500000)⟩,
   ⟨areaIndex (4,5,7),true,(40711/125000)⟩, ⟨areaIndex (3,5,9),true,(174107/500000)⟩, ⟨areaIndex (3,5,7),true,(20297/62500)⟩,
   ⟨areaIndex (2,4,9),true,(3953/12500)⟩, ⟨areaIndex (2,4,5),true,(48703/125000)⟩, ⟨areaIndex (1,2,4),true,(46861/125000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 46,[334, 14, 58, 34, 273],⟨areaIndex (0,2,5),true,(98201/1000000)⟩⟩, .regular ⟨.polynomial 47,[0, 294, 326, 15, 33],⟨areaIndex (0,3,5),true,(111861/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[4, 329, 30, 17, 298, 0, 25],⟨areaIndex (2,5,8),true,(168787/1000000)⟩⟩, .regular ⟨.polynomial 53,[45, 29, 296, 21, 13, 330, 234],⟨areaIndex (0,4,8),true,(97039/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[311, 17, 322, 15, 52, 304, 41],⟨areaIndex (0,1,7),true,(86433/500000)⟩⟩, .regular ⟨.polynomial 58,[13, 304, 33, 47, 6, 305, 37],⟨areaIndex (3,7,8),true,(56317/500000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 15, 290, 48, 13, 305, 38],⟨areaIndex (3,8,9),true,(18431/125000)⟩⟩, .regular ⟨.polynomial 54,[49, 57, 307, 14, 311, 12, 43],⟨areaIndex (3,4,7),true,(37339/250000)⟩⟩,
   .regular ⟨.polynomial 13,[20, 36, 321, 304, 42, 2, 239],⟨areaIndex (1,7,8),true,(1727/12500)⟩⟩, .regular ⟨.polynomial 14,[322, 327, 7, 316, 343, 297, 291],⟨areaIndex (5,7,9),true,(25041/250000)⟩⟩,
   .regular ⟨.polynomial 15,[25, 294, 8, 304, 9, 3, 241],⟨areaIndex (0,8,9),true,(62401/500000)⟩⟩, .regular ⟨.polynomial 16,[6, 329, 318],⟨areaIndex (0,1,9),true,(179433/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(179433/500000)⟩, ⟨areaIndex (0,8,9),true,(62401/500000)⟩, ⟨areaIndex (5,7,9),true,(25041/250000)⟩,
   ⟨areaIndex (1,7,8),true,(1727/12500)⟩, ⟨areaIndex (3,4,7),true,(37339/250000)⟩, ⟨areaIndex (3,8,9),true,(18431/125000)⟩,
   ⟨areaIndex (3,7,8),true,(56317/500000)⟩, ⟨areaIndex (0,1,7),true,(86433/500000)⟩, ⟨areaIndex (0,4,8),true,(97039/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(168787/1000000)⟩, ⟨areaIndex (0,3,5),true,(111861/1000000)⟩, ⟨areaIndex (0,2,5),true,(98201/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 17,[30, 8, 311],⟨areaIndex (0,2,4),true,(406461/1000000)⟩⟩, .regular ⟨.polynomial 55,[9, 29, 299],⟨areaIndex (0,4,7),true,(316069/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 3, 14],⟨areaIndex (0,4,9),true,(17279/50000)⟩⟩, .regular ⟨.polynomial 56,[18, 327, 319],⟨areaIndex (1,2,3),true,(143267/500000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 323, 299],⟨areaIndex (1,8,9),true,(1013/3125)⟩⟩, .regular ⟨.polynomial 21,[321, 317, 9],⟨areaIndex (2,3,4),true,(83839/250000)⟩⟩,
   .regular ⟨.polynomial 49,[322, 314, 12],⟨areaIndex (2,3,8),true,(149317/500000)⟩⟩, .regular ⟨.polynomial 22,[318, 16, 46],⟨areaIndex (2,4,5),true,(97649/250000)⟩⟩,
   .regular ⟨.polynomial 24,[22, 315, 10],⟨areaIndex (2,5,9),true,(71909/200000)⟩⟩, .regular ⟨.polynomial 26,[48, 21, 305],⟨areaIndex (4,5,9),true,(86387/250000)⟩⟩,
   .regular ⟨.polynomial 27,[2],⟨areaIndex (2,4,9),false,(152351/250000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (2,5,9),false,(163613/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(163613/250000)⟩, ⟨areaIndex (2,4,9),false,(152351/250000)⟩, ⟨areaIndex (4,5,9),true,(86387/250000)⟩,
   ⟨areaIndex (2,5,9),true,(71909/200000)⟩, ⟨areaIndex (2,4,5),true,(97649/250000)⟩, ⟨areaIndex (2,3,8),true,(149317/500000)⟩,
   ⟨areaIndex (2,3,4),true,(83839/250000)⟩, ⟨areaIndex (1,8,9),true,(1013/3125)⟩, ⟨areaIndex (1,2,3),true,(143267/500000)⟩,
   ⟨areaIndex (0,4,9),true,(17279/50000)⟩, ⟨areaIndex (0,4,7),true,(316069/1000000)⟩, ⟨areaIndex (0,2,4),true,(406461/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 28,[3],⟨areaIndex (4,5,9),false,(128091/200000)⟩⟩, .regular ⟨.polynomial 29,[9],⟨areaIndex (1,2,5),true,(143267/500000)⟩⟩,
   .regular ⟨.polynomial 30,[40],⟨areaIndex (3,4,5),false,(296271/1000000)⟩⟩, .regular ⟨.polynomial 31,[9],⟨areaIndex (2,4,5),false,(166161/250000)⟩⟩,
   .regular ⟨.polynomial 31,[8],⟨areaIndex (2,3,4),false,(152351/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[310, 336, 347, 24, 14, 338],⟨areaIndex (4,7,9),true,(130457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[310, 11, 357, 48, 28, 44],⟨areaIndex (3,5,8),true,(110991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[310, 326, 349, 35, 57, 28, 315],⟨areaIndex (5,7,8),true,(26009/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[55, 26, 48, 359, 357, 325, 38],⟨areaIndex (4,5,8),true,(129063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[307, 325, 343, 344, 367, 31, 358],⟨areaIndex (0,5,8),true,(47531/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[305, 34, 17, 344, 310, 5, 336],⟨areaIndex (2,3,8),false,(575957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[6, 27, 335, 339, 50, 22],⟨areaIndex (0,2,7),true,(43201/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(43201/250000)⟩, ⟨areaIndex (2,3,8),false,(575957/1000000)⟩, ⟨areaIndex (0,5,8),true,(47531/500000)⟩,
   ⟨areaIndex (4,5,8),true,(129063/1000000)⟩, ⟨areaIndex (5,7,8),true,(26009/250000)⟩, ⟨areaIndex (3,5,8),true,(110991/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(130457/1000000)⟩, ⟨areaIndex (2,3,4),false,(152351/250000)⟩, ⟨areaIndex (2,4,5),false,(166161/250000)⟩,
   ⟨areaIndex (3,4,5),false,(296271/1000000)⟩, ⟨areaIndex (1,2,5),true,(143267/500000)⟩, ⟨areaIndex (4,5,9),false,(128091/200000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[7, 28, 336, 340, 316, 365],⟨areaIndex (0,3,7),false,(29961/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[8, 29, 337, 341, 21, 48],⟨areaIndex (1,2,7),true,(50469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 30, 338, 342, 269, 331],⟨areaIndex (3,5,7),false,(615977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 31, 339, 343, 11, 12],⟨areaIndex (4,5,7),false,(253499/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[5, 34, 336, 344, 39, 38, 6],⟨areaIndex (0,5,7),true,(24597/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 9, 35, 10, 56, 40, 5],⟨areaIndex (0,2,8),true,(43531/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 10, 328, 9, 53, 16, 4],⟨areaIndex (1,2,8),true,(47799/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[18, 327, 43, 10, 29, 2, 361],⟨areaIndex (0,7,8),true,(3951/31250)⟩⟩,
   .regular ⟨.polynomial 32,[0, 340],⟨areaIndex (0,2,3),true,(363141/500000)⟩⟩, .regular ⟨.polynomial 33,[341, 13],⟨areaIndex (2,3,5),true,(351943/500000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 42, 345],⟨areaIndex (0,2,4),true,(203847/500000)⟩⟩, .regular ⟨.polynomial 50,[9, 359, 351],⟨areaIndex (1,2,3),true,(143469/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(143469/500000)⟩, ⟨areaIndex (0,2,4),true,(203847/500000)⟩, ⟨areaIndex (2,3,5),true,(351943/500000)⟩,
   ⟨areaIndex (0,2,3),true,(363141/500000)⟩, ⟨areaIndex (0,7,8),true,(3951/31250)⟩, ⟨areaIndex (1,2,8),true,(47799/250000)⟩,
   ⟨areaIndex (0,2,8),true,(43531/200000)⟩, ⟨areaIndex (0,5,7),true,(24597/250000)⟩, ⟨areaIndex (4,5,7),false,(253499/500000)⟩,
   ⟨areaIndex (3,5,7),false,(615977/1000000)⟩, ⟨areaIndex (1,2,7),true,(50469/500000)⟩, ⟨areaIndex (0,3,7),false,(29961/50000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 39,[5, 358, 347],⟨areaIndex (1,2,4),true,(94299/250000)⟩⟩, .regular ⟨.polynomial 41,[348, 46, 16],⟨areaIndex (2,4,5),true,(7817/20000)⟩⟩,
   .regular ⟨.polynomial 42,[350, 345, 20],⟨areaIndex (2,4,9),true,(316457/1000000)⟩⟩, .regular ⟨.polynomial 57,[20, 45, 19],⟨areaIndex (3,5,7),true,(327661/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[21, 45, 336],⟨areaIndex (3,5,9),true,(351439/1000000)⟩⟩, .regular ⟨.polynomial 45,[20, 339, 21],⟨areaIndex (4,5,7),true,(326099/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[21, 54, 338],⟨areaIndex (4,5,9),true,(172901/500000)⟩⟩, .regular ⟨.polynomial 1,[10, 355, 8, 359, 26],⟨areaIndex (0,2,7),true,(173053/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[8, 356, 7, 360, 27],⟨areaIndex (1,2,7),true,(12669/125000)⟩⟩, .regular ⟨.polynomial 2,[11, 357, 361, 7, 28],⟨areaIndex (2,5,7),true,(33413/200000)⟩⟩,
   .regular ⟨.polynomial 3,[56, 39, 385, 12, 338],⟨areaIndex (3,5,8),true,(111007/1000000)⟩⟩, .regular ⟨.polynomial 4,[369, 8, 368, 358, 334],⟨areaIndex (4,8,9),true,(24753/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(24753/200000)⟩, ⟨areaIndex (3,5,8),true,(111007/1000000)⟩, ⟨areaIndex (2,5,7),true,(33413/200000)⟩,
   ⟨areaIndex (1,2,7),true,(12669/125000)⟩, ⟨areaIndex (0,2,7),true,(173053/1000000)⟩, ⟨areaIndex (4,5,9),true,(172901/500000)⟩,
   ⟨areaIndex (4,5,7),true,(326099/1000000)⟩, ⟨areaIndex (3,5,9),true,(351439/1000000)⟩, ⟨areaIndex (3,5,7),true,(327661/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(316457/1000000)⟩, ⟨areaIndex (2,4,5),true,(7817/20000)⟩, ⟨areaIndex (1,2,4),true,(94299/250000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 46,[394, 14, 58, 34, 333],⟨areaIndex (0,2,5),true,(49317/500000)⟩⟩, .regular ⟨.polynomial 47,[0, 354, 386, 15, 33],⟨areaIndex (0,3,5),true,(28073/250000)⟩⟩,
   .regular ⟨.polynomial 59,[4, 389, 30, 17, 358, 0, 25],⟨areaIndex (2,5,8),true,(169453/1000000)⟩⟩, .regular ⟨.polynomial 53,[45, 29, 356, 21, 13, 390, 294],⟨areaIndex (0,4,8),true,(97541/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[371, 17, 382, 15, 52, 364, 41],⟨areaIndex (0,1,7),true,(87273/500000)⟩⟩, .regular ⟨.polynomial 58,[13, 364, 33, 47, 6, 365, 37],⟨areaIndex (3,7,8),true,(113873/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 15, 350, 48, 13, 365, 38],⟨areaIndex (3,8,9),true,(148953/1000000)⟩⟩, .regular ⟨.polynomial 54,[49, 57, 367, 14, 371, 12, 43],⟨areaIndex (3,4,7),true,(75203/500000)⟩⟩,
   .regular ⟨.polynomial 13,[20, 36, 381, 364, 42, 2, 299],⟨areaIndex (1,7,8),true,(138931/1000000)⟩⟩, .regular ⟨.polynomial 14,[382, 387, 7, 376, 403, 357, 351],⟨areaIndex (5,7,9),true,(25053/250000)⟩⟩,
   .regular ⟨.polynomial 15,[25, 354, 8, 364, 9, 3, 301],⟨areaIndex (0,8,9),true,(12521/100000)⟩⟩, .regular ⟨.polynomial 16,[6, 389, 378],⟨areaIndex (0,1,9),true,(180273/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(180273/500000)⟩, ⟨areaIndex (0,8,9),true,(12521/100000)⟩, ⟨areaIndex (5,7,9),true,(25053/250000)⟩,
   ⟨areaIndex (1,7,8),true,(138931/1000000)⟩, ⟨areaIndex (3,4,7),true,(75203/500000)⟩, ⟨areaIndex (3,8,9),true,(148953/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(113873/1000000)⟩, ⟨areaIndex (0,1,7),true,(87273/500000)⟩, ⟨areaIndex (0,4,8),true,(97541/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(169453/1000000)⟩, ⟨areaIndex (0,3,5),true,(28073/250000)⟩, ⟨areaIndex (0,2,5),true,(49317/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 17,[30, 8, 371],⟨areaIndex (0,2,4),true,(102049/250000)⟩⟩, .regular ⟨.polynomial 55,[9, 29, 359],⟨areaIndex (0,4,7),true,(316973/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 3, 14],⟨areaIndex (0,4,9),true,(86629/250000)⟩⟩, .regular ⟨.polynomial 56,[18, 387, 379],⟨areaIndex (1,2,3),true,(35919/125000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 383, 359],⟨areaIndex (1,8,9),true,(324931/1000000)⟩⟩, .regular ⟨.polynomial 21,[381, 377, 9],⟨areaIndex (2,3,4),true,(168203/500000)⟩⟩,
   .regular ⟨.polynomial 49,[382, 374, 12],⟨areaIndex (2,3,8),true,(299873/1000000)⟩⟩, .regular ⟨.polynomial 22,[378, 16, 46],⟨areaIndex (2,4,5),true,(97879/250000)⟩⟩,
   .regular ⟨.polynomial 24,[22, 375, 10],⟨areaIndex (2,5,9),true,(360277/1000000)⟩⟩, .regular ⟨.polynomial 26,[48, 21, 365],⟨areaIndex (4,5,9),true,(86457/250000)⟩⟩,
   .regular ⟨.polynomial 27,[2],⟨areaIndex (2,4,9),false,(152121/250000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (2,5,9),false,(163543/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(163543/250000)⟩, ⟨areaIndex (2,4,9),false,(152121/250000)⟩, ⟨areaIndex (4,5,9),true,(86457/250000)⟩,
   ⟨areaIndex (2,5,9),true,(360277/1000000)⟩, ⟨areaIndex (2,4,5),true,(97879/250000)⟩, ⟨areaIndex (2,3,8),true,(299873/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(168203/500000)⟩, ⟨areaIndex (1,8,9),true,(324931/1000000)⟩, ⟨areaIndex (1,2,3),true,(35919/125000)⟩,
   ⟨areaIndex (0,4,9),true,(86629/250000)⟩, ⟨areaIndex (0,4,7),true,(316973/1000000)⟩, ⟨areaIndex (0,2,4),true,(102049/250000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 28,[3],⟨areaIndex (4,5,9),false,(639723/1000000)⟩⟩, .regular ⟨.polynomial 29,[9],⟨areaIndex (1,2,5),true,(35919/125000)⟩⟩,
   .regular ⟨.polynomial 30,[40],⟨areaIndex (3,4,5),false,(148057/500000)⟩⟩, .regular ⟨.polynomial 31,[9],⟨areaIndex (2,4,5),false,(331797/500000)⟩⟩,
   .regular ⟨.polynomial 31,[8],⟨areaIndex (2,3,4),false,(152121/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[370, 396, 407, 24, 14, 398],⟨areaIndex (4,7,9),true,(65287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[370, 11, 417, 48, 28, 44],⟨areaIndex (3,5,8),true,(27827/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[370, 386, 409, 35, 57, 28, 375],⟨areaIndex (5,7,8),true,(6509/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[55, 26, 48, 419, 417, 385, 38],⟨areaIndex (4,5,8),true,(129177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[367, 385, 403, 404, 427, 31, 418],⟨areaIndex (0,5,8),true,(95109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[365, 34, 17, 404, 370, 5, 396],⟨areaIndex (2,3,8),false,(71943/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[6, 27, 395, 399, 50, 22],⟨areaIndex (0,2,7),true,(10837/62500)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(10837/62500)⟩, ⟨areaIndex (2,3,8),false,(71943/125000)⟩, ⟨areaIndex (0,5,8),true,(95109/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(129177/1000000)⟩, ⟨areaIndex (5,7,8),true,(6509/62500)⟩, ⟨areaIndex (3,5,8),true,(27827/250000)⟩,
   ⟨areaIndex (4,7,9),true,(65287/500000)⟩, ⟨areaIndex (2,3,4),false,(152121/250000)⟩, ⟨areaIndex (2,4,5),false,(331797/500000)⟩,
   ⟨areaIndex (3,4,5),false,(148057/500000)⟩, ⟨areaIndex (1,2,5),true,(35919/125000)⟩, ⟨areaIndex (4,5,9),false,(639723/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[7, 28, 396, 400, 376, 425],⟨areaIndex (0,3,7),false,(29939/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[8, 29, 397, 401, 21, 48],⟨areaIndex (1,2,7),true,(1587/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 30, 398, 402, 329, 391],⟨areaIndex (3,5,7),false,(615537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 31, 399, 403, 11, 12],⟨areaIndex (4,5,7),false,(253003/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[5, 34, 396, 404, 39, 38, 6],⟨areaIndex (0,5,7),true,(49291/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 9, 35, 10, 56, 40, 5],⟨areaIndex (0,2,8),true,(43669/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 10, 388, 9, 53, 16, 4],⟨areaIndex (1,2,8),true,(96221/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[18, 387, 43, 10, 29, 2, 421],⟨areaIndex (0,7,8),true,(1583/12500)⟩⟩,
   .regular ⟨.polynomial 32,[0, 400],⟨areaIndex (0,2,3),true,(72649/100000)⟩⟩, .regular ⟨.polynomial 33,[401, 13],⟨areaIndex (2,3,5),true,(351997/500000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 42, 405],⟨areaIndex (0,2,4),true,(204443/500000)⟩⟩, .regular ⟨.polynomial 50,[9, 419, 411],⟨areaIndex (1,2,3),true,(17973/62500)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(17973/62500)⟩, ⟨areaIndex (0,2,4),true,(204443/500000)⟩, ⟨areaIndex (2,3,5),true,(351997/500000)⟩,
   ⟨areaIndex (0,2,3),true,(72649/100000)⟩, ⟨areaIndex (0,7,8),true,(1583/12500)⟩, ⟨areaIndex (1,2,8),true,(96221/500000)⟩,
   ⟨areaIndex (0,2,8),true,(43669/200000)⟩, ⟨areaIndex (0,5,7),true,(49291/500000)⟩, ⟨areaIndex (4,5,7),false,(253003/500000)⟩,
   ⟨areaIndex (3,5,7),false,(615537/1000000)⟩, ⟨areaIndex (1,2,7),true,(1587/15625)⟩, ⟨areaIndex (0,3,7),false,(29939/50000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 39,[5, 418, 407],⟨areaIndex (1,2,4),true,(189221/500000)⟩⟩, .regular ⟨.polynomial 41,[408, 46, 16],⟨areaIndex (2,4,5),true,(39163/100000)⟩⟩,
   .regular ⟨.polynomial 42,[410, 405, 20],⟨areaIndex (2,4,9),true,(158287/500000)⟩⟩, .regular ⟨.polynomial 57,[20, 45, 19],⟨areaIndex (3,5,7),true,(13173/40000)⟩⟩,
   .regular ⟨.polynomial 44,[21, 45, 396],⟨areaIndex (3,5,9),true,(353261/1000000)⟩⟩, .regular ⟨.polynomial 45,[20, 399, 21],⟨areaIndex (4,5,7),true,(326321/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[21, 54, 398],⟨areaIndex (4,5,9),true,(172971/500000)⟩⟩, .regular ⟨.polynomial 1,[10, 415, 8, 419, 26],⟨areaIndex (0,2,7),true,(173529/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[8, 416, 7, 420, 27],⟨areaIndex (1,2,7),true,(3181/31250)⟩⟩, .regular ⟨.polynomial 2,[11, 417, 421, 7, 28],⟨areaIndex (2,5,7),true,(167453/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[56, 39, 445, 12, 398],⟨areaIndex (3,5,8),true,(111319/1000000)⟩⟩, .regular ⟨.polynomial 4,[429, 8, 428, 418, 394],⟨areaIndex (4,8,9),true,(123779/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(123779/1000000)⟩, ⟨areaIndex (3,5,8),true,(111319/1000000)⟩, ⟨areaIndex (2,5,7),true,(167453/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(3181/31250)⟩, ⟨areaIndex (0,2,7),true,(173529/1000000)⟩, ⟨areaIndex (4,5,9),true,(172971/500000)⟩,
   ⟨areaIndex (4,5,7),true,(326321/1000000)⟩, ⟨areaIndex (3,5,9),true,(353261/1000000)⟩, ⟨areaIndex (3,5,7),true,(13173/40000)⟩,
   ⟨areaIndex (2,4,9),true,(158287/500000)⟩, ⟨areaIndex (2,4,5),true,(39163/100000)⟩, ⟨areaIndex (1,2,4),true,(189221/500000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 46,[454, 14, 58, 34, 393],⟨areaIndex (0,2,5),true,(49431/500000)⟩⟩, .regular ⟨.polynomial 47,[0, 414, 446, 15, 33],⟨areaIndex (0,3,5),true,(112517/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[4, 449, 30, 17, 418, 0, 25],⟨areaIndex (2,5,8),true,(169839/1000000)⟩⟩, .regular ⟨.polynomial 53,[45, 29, 416, 21, 13, 450, 354],⟨areaIndex (0,4,8),true,(4891/50000)⟩⟩,
   .regular ⟨.polynomial 9,[431, 17, 442, 15, 52, 424, 41],⟨areaIndex (0,1,7),true,(175439/1000000)⟩⟩, .regular ⟨.polynomial 58,[13, 424, 33, 47, 6, 425, 37],⟨areaIndex (3,7,8),true,(114549/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 15, 410, 48, 13, 425, 38],⟨areaIndex (3,8,9),true,(149759/1000000)⟩⟩, .regular ⟨.polynomial 54,[49, 57, 427, 14, 431, 12, 43],⟨areaIndex (3,4,7),true,(30187/200000)⟩⟩,
   .regular ⟨.polynomial 13,[20, 36, 441, 424, 42, 2, 359],⟨areaIndex (1,7,8),true,(27871/200000)⟩⟩, .regular ⟨.polynomial 14,[442, 447, 7, 436, 463, 417, 411],⟨areaIndex (5,7,9),true,(50119/500000)⟩⟩,
   .regular ⟨.polynomial 15,[25, 414, 8, 424, 9, 3, 361],⟨areaIndex (0,8,9),true,(5017/40000)⟩⟩, .regular ⟨.polynomial 16,[6, 449, 438],⟨areaIndex (0,1,9),true,(361439/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(361439/1000000)⟩, ⟨areaIndex (0,8,9),true,(5017/40000)⟩, ⟨areaIndex (5,7,9),true,(50119/500000)⟩,
   ⟨areaIndex (1,7,8),true,(27871/200000)⟩, ⟨areaIndex (3,4,7),true,(30187/200000)⟩, ⟨areaIndex (3,8,9),true,(149759/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(114549/1000000)⟩, ⟨areaIndex (0,1,7),true,(175439/1000000)⟩, ⟨areaIndex (0,4,8),true,(4891/50000)⟩,
   ⟨areaIndex (2,5,8),true,(169839/1000000)⟩, ⟨areaIndex (0,3,5),true,(112517/1000000)⟩, ⟨areaIndex (0,2,5),true,(49431/500000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 17,[30, 8, 431],⟨areaIndex (0,2,4),true,(81833/200000)⟩⟩, .regular ⟨.polynomial 55,[9, 29, 419],⟨areaIndex (0,4,7),true,(15873/50000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 3, 14],⟨areaIndex (0,4,9),true,(21689/62500)⟩⟩, .regular ⟨.polynomial 56,[18, 447, 439],⟨areaIndex (1,2,3),true,(17987/62500)⟩⟩,
   .regular ⟨.polynomial 20,[7, 443, 419],⟨areaIndex (1,8,9),true,(65071/200000)⟩⟩, .regular ⟨.polynomial 21,[441, 437, 9],⟨areaIndex (2,3,4),true,(67387/200000)⟩⟩,
   .regular ⟨.polynomial 49,[442, 434, 12],⟨areaIndex (2,3,8),true,(300549/1000000)⟩⟩, .regular ⟨.polynomial 22,[438, 16, 46],⟨areaIndex (2,4,5),true,(24501/62500)⟩⟩,
   .regular ⟨.polynomial 24,[22, 435, 10],⟨areaIndex (2,5,9),true,(360691/1000000)⟩⟩, .regular ⟨.polynomial 26,[48, 21, 425],⟨areaIndex (4,5,9),true,(86489/250000)⟩⟩,
   .regular ⟨.polynomial 27,[2],⟨areaIndex (2,4,9),false,(37999/62500)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (2,5,9),false,(163511/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(163511/250000)⟩, ⟨areaIndex (2,4,9),false,(37999/62500)⟩, ⟨areaIndex (4,5,9),true,(86489/250000)⟩,
   ⟨areaIndex (2,5,9),true,(360691/1000000)⟩, ⟨areaIndex (2,4,5),true,(24501/62500)⟩, ⟨areaIndex (2,3,8),true,(300549/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(67387/200000)⟩, ⟨areaIndex (1,8,9),true,(65071/200000)⟩, ⟨areaIndex (1,2,3),true,(17987/62500)⟩,
   ⟨areaIndex (0,4,9),true,(21689/62500)⟩, ⟨areaIndex (0,4,7),true,(15873/50000)⟩, ⟨areaIndex (0,2,4),true,(81833/200000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 28,[3],⟨areaIndex (4,5,9),false,(639309/1000000)⟩⟩, .regular ⟨.polynomial 29,[9],⟨areaIndex (1,2,5),true,(17987/62500)⟩⟩,
   .regular ⟨.polynomial 30,[40],⟨areaIndex (3,4,5),false,(148003/500000)⟩⟩, .regular ⟨.polynomial 31,[9],⟨areaIndex (2,4,5),false,(132613/200000)⟩⟩,
   .regular ⟨.polynomial 31,[8],⟨areaIndex (2,3,4),false,(37999/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[430, 456, 467, 24, 14, 458],⟨areaIndex (4,7,9),true,(65319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[430, 11, 477, 48, 28, 44],⟨areaIndex (3,5,8),true,(111481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[430, 446, 469, 35, 57, 28, 435],⟨areaIndex (5,7,8),true,(20841/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[55, 26, 48, 479, 477, 445, 38],⟨areaIndex (4,5,8),true,(64619/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[427, 445, 463, 464, 487, 31, 478],⟨areaIndex (0,5,8),true,(95133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[425, 34, 17, 464, 430, 5, 456],⟨areaIndex (2,3,8),false,(575319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[6, 27, 455, 459, 50, 22],⟨areaIndex (0,2,7),true,(86857/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(86857/500000)⟩, ⟨areaIndex (2,3,8),false,(575319/1000000)⟩, ⟨areaIndex (0,5,8),true,(95133/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(64619/500000)⟩, ⟨areaIndex (5,7,8),true,(20841/200000)⟩, ⟨areaIndex (3,5,8),true,(111481/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(65319/500000)⟩, ⟨areaIndex (2,3,4),false,(37999/62500)⟩, ⟨areaIndex (2,4,5),false,(132613/200000)⟩,
   ⟨areaIndex (3,4,5),false,(148003/500000)⟩, ⟨areaIndex (1,2,5),true,(17987/62500)⟩, ⟨areaIndex (4,5,9),false,(639309/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[7, 28, 456, 460, 436, 485],⟨areaIndex (0,3,7),false,(29927/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[8, 29, 457, 461, 21, 48],⟨areaIndex (1,2,7),true,(10191/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 30, 458, 462, 389, 451],⟨areaIndex (3,5,7),false,(615297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 31, 459, 463, 11, 12],⟨areaIndex (4,5,7),false,(505493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[5, 34, 456, 464, 39, 38, 6],⟨areaIndex (0,5,7),true,(19737/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 9, 35, 10, 56, 40, 5],⟨areaIndex (0,2,8),true,(218717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 10, 448, 9, 53, 16, 4],⟨areaIndex (1,2,8),true,(96557/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[18, 447, 43, 10, 29, 2, 481],⟨areaIndex (0,7,8),true,(3961/31250)⟩⟩,
   .regular ⟨.polynomial 32,[0, 460],⟨areaIndex (0,2,3),true,(363301/500000)⟩⟩, .regular ⟨.polynomial 33,[461, 13],⟨areaIndex (2,3,5),true,(140811/200000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 42, 465],⟨areaIndex (0,2,4),true,(409537/1000000)⟩⟩, .regular ⟨.polynomial 50,[9, 479, 471],⟨areaIndex (1,2,3),true,(28791/100000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(28791/100000)⟩, ⟨areaIndex (0,2,4),true,(409537/1000000)⟩, ⟨areaIndex (2,3,5),true,(140811/200000)⟩,
   ⟨areaIndex (0,2,3),true,(363301/500000)⟩, ⟨areaIndex (0,7,8),true,(3961/31250)⟩, ⟨areaIndex (1,2,8),true,(96557/500000)⟩,
   ⟨areaIndex (0,2,8),true,(218717/1000000)⟩, ⟨areaIndex (0,5,7),true,(19737/200000)⟩, ⟨areaIndex (4,5,7),false,(505493/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(615297/1000000)⟩, ⟨areaIndex (1,2,7),true,(10191/100000)⟩, ⟨areaIndex (0,3,7),false,(29927/50000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 39,[5, 478, 467],⟨areaIndex (1,2,4),true,(189557/500000)⟩⟩, .regular ⟨.polynomial 41,[468, 46, 16],⟨areaIndex (2,4,5),true,(392077/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[470, 465, 20],⟨areaIndex (2,4,9),true,(158319/500000)⟩⟩, .regular ⟨.polynomial 57,[20, 45, 19],⟨areaIndex (3,5,7),true,(66047/200000)⟩⟩,
   .regular ⟨.polynomial 44,[21, 45, 456],⟨areaIndex (3,5,9),true,(1107/3125)⟩⟩, .regular ⟨.polynomial 45,[20, 459, 21],⟨areaIndex (4,5,7),true,(326443/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[21, 54, 458],⟨areaIndex (4,5,9),true,(346017/1000000)⟩⟩, .regular ⟨.polynomial 1,[10, 475, 8, 479, 26],⟨areaIndex (0,2,7),true,(43447/250000)⟩⟩,
   .regular ⟨.polynomial 52,[8, 476, 7, 480, 27],⟨areaIndex (1,2,7),true,(102031/1000000)⟩⟩, .regular ⟨.polynomial 2,[11, 477, 481, 7, 28],⟨areaIndex (2,5,7),true,(167669/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[56, 39, 505, 12, 458],⟨areaIndex (3,5,8),true,(111487/1000000)⟩⟩, .regular ⟨.polynomial 4,[489, 8, 488, 478, 454],⟨areaIndex (4,8,9),true,(123787/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(123787/1000000)⟩, ⟨areaIndex (3,5,8),true,(111487/1000000)⟩, ⟨areaIndex (2,5,7),true,(167669/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(102031/1000000)⟩, ⟨areaIndex (0,2,7),true,(43447/250000)⟩, ⟨areaIndex (4,5,9),true,(346017/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(326443/1000000)⟩, ⟨areaIndex (3,5,9),true,(1107/3125)⟩, ⟨areaIndex (3,5,7),true,(66047/200000)⟩,
   ⟨areaIndex (2,4,9),true,(158319/500000)⟩, ⟨areaIndex (2,4,5),true,(392077/1000000)⟩, ⟨areaIndex (1,2,4),true,(189557/500000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 46,[514, 14, 58, 34, 453],⟨areaIndex (0,2,5),true,(98983/1000000)⟩⟩, .regular ⟨.polynomial 47,[0, 474, 506, 15, 33],⟨areaIndex (0,3,5),true,(14079/125000)⟩⟩,
   .regular ⟨.polynomial 59,[4, 509, 30, 17, 478, 0, 25],⟨areaIndex (2,5,8),true,(170053/1000000)⟩⟩, .regular ⟨.polynomial 53,[45, 29, 476, 21, 13, 510, 414],⟨areaIndex (0,4,8),true,(6123/62500)⟩⟩,
   .regular ⟨.polynomial 9,[491, 17, 502, 15, 52, 484, 41],⟨areaIndex (0,1,7),true,(175923/1000000)⟩⟩, .regular ⟨.polynomial 58,[13, 484, 33, 47, 6, 485, 37],⟨areaIndex (3,7,8),true,(57453/500000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 15, 470, 48, 13, 485, 38],⟨areaIndex (3,8,9),true,(150181/1000000)⟩⟩, .regular ⟨.polynomial 54,[49, 57, 487, 14, 491, 12, 43],⟨areaIndex (3,4,7),true,(151209/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[20, 36, 501, 484, 42, 2, 419],⟨areaIndex (1,7,8),true,(69791/500000)⟩⟩, .regular ⟨.polynomial 14,[502, 507, 7, 496, 523, 477, 471],⟨areaIndex (5,7,9),true,(100251/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[25, 474, 8, 484, 9, 3, 421],⟨areaIndex (0,8,9),true,(62769/500000)⟩⟩, .regular ⟨.polynomial 16,[6, 509, 498],⟨areaIndex (0,1,9),true,(361923/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(361923/1000000)⟩, ⟨areaIndex (0,8,9),true,(62769/500000)⟩, ⟨areaIndex (5,7,9),true,(100251/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(69791/500000)⟩, ⟨areaIndex (3,4,7),true,(151209/1000000)⟩, ⟨areaIndex (3,8,9),true,(150181/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(57453/500000)⟩, ⟨areaIndex (0,1,7),true,(175923/1000000)⟩, ⟨areaIndex (0,4,8),true,(6123/62500)⟩,
   ⟨areaIndex (2,5,8),true,(170053/1000000)⟩, ⟨areaIndex (0,3,5),true,(14079/125000)⟩, ⟨areaIndex (0,2,5),true,(98983/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 17,[30, 8, 491],⟨areaIndex (0,2,4),true,(81937/200000)⟩⟩, .regular ⟨.polynomial 55,[9, 29, 479],⟨areaIndex (0,4,7),true,(7943/25000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 3, 14],⟨areaIndex (0,4,9),true,(347293/1000000)⟩⟩, .regular ⟨.polynomial 56,[18, 507, 499],⟨areaIndex (1,2,3),true,(288031/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 503, 479],⟨areaIndex (1,8,9),true,(162791/500000)⟩⟩, .regular ⟨.polynomial 21,[501, 497, 9],⟨areaIndex (2,3,4),true,(337209/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[502, 494, 12],⟨areaIndex (2,3,8),true,(150453/500000)⟩⟩, .regular ⟨.polynomial 22,[498, 16, 46],⟨areaIndex (2,4,5),true,(392291/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[22, 495, 10],⟨areaIndex (2,5,9),true,(9023/25000)⟩⟩, .regular ⟨.polynomial 26,[48, 21, 485],⟨areaIndex (4,5,9),true,(13841/40000)⟩⟩,
   .regular ⟨.polynomial 27,[2],⟨areaIndex (2,4,9),false,(607709/1000000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (2,5,9),false,(26159/40000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(26159/40000)⟩, ⟨areaIndex (2,4,9),false,(607709/1000000)⟩, ⟨areaIndex (4,5,9),true,(13841/40000)⟩,
   ⟨areaIndex (2,5,9),true,(9023/25000)⟩, ⟨areaIndex (2,4,5),true,(392291/1000000)⟩, ⟨areaIndex (2,3,8),true,(150453/500000)⟩,
   ⟨areaIndex (2,3,4),true,(337209/1000000)⟩, ⟨areaIndex (1,8,9),true,(162791/500000)⟩, ⟨areaIndex (1,2,3),true,(288031/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(347293/1000000)⟩, ⟨areaIndex (0,4,7),true,(7943/25000)⟩, ⟨areaIndex (0,2,4),true,(81937/200000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 28,[3],⟨areaIndex (4,5,9),false,(15977/25000)⟩⟩, .regular ⟨.polynomial 29,[9],⟨areaIndex (1,2,5),true,(288031/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[40],⟨areaIndex (3,4,5),false,(59189/200000)⟩⟩, .regular ⟨.polynomial 31,[9],⟨areaIndex (2,4,5),false,(662791/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[8],⟨areaIndex (2,3,4),false,(607709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[490, 516, 527, 24, 14, 518],⟨areaIndex (4,7,9),true,(8167/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[490, 11, 537, 48, 28, 44],⟨areaIndex (3,5,8),true,(111571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[490, 506, 529, 35, 57, 28, 495],⟨areaIndex (5,7,8),true,(104239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[55, 26, 48, 539, 537, 505, 38],⟨areaIndex (4,5,8),true,(129271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[487, 505, 523, 524, 547, 31, 538],⟨areaIndex (0,5,8),true,(47573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[485, 34, 17, 524, 490, 5, 516],⟨areaIndex (2,3,8),false,(115039/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[6, 27, 515, 519, 50, 22],⟨areaIndex (0,2,7),true,(17389/100000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(17389/100000)⟩, ⟨areaIndex (2,3,8),false,(115039/200000)⟩, ⟨areaIndex (0,5,8),true,(47573/500000)⟩,
   ⟨areaIndex (4,5,8),true,(129271/1000000)⟩, ⟨areaIndex (5,7,8),true,(104239/1000000)⟩, ⟨areaIndex (3,5,8),true,(111571/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(8167/62500)⟩, ⟨areaIndex (2,3,4),false,(607709/1000000)⟩, ⟨areaIndex (2,4,5),false,(662791/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(59189/200000)⟩, ⟨areaIndex (1,2,5),true,(288031/1000000)⟩, ⟨areaIndex (4,5,9),false,(15977/25000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[7, 28, 516, 520, 496, 545],⟨areaIndex (0,3,7),false,(74801/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[8, 29, 517, 521, 21, 48],⟨areaIndex (1,2,7),true,(20419/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 30, 518, 522, 449, 511],⟨areaIndex (3,5,7),false,(123033/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 31, 519, 523, 11, 12],⟨areaIndex (4,5,7),false,(252611/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[5, 34, 516, 524, 39, 38, 6],⟨areaIndex (0,5,7),true,(98739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 9, 35, 10, 56, 40, 5],⟨areaIndex (0,2,8),true,(109459/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 10, 508, 9, 53, 16, 4],⟨areaIndex (1,2,8),true,(193477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[18, 507, 43, 10, 29, 2, 541],⟨areaIndex (0,7,8),true,(126813/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 520],⟨areaIndex (0,2,3),true,(726663/1000000)⟩⟩, .regular ⟨.polynomial 33,[521, 13],⟨areaIndex (2,3,5),true,(704089/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 42, 525],⟨areaIndex (0,2,4),true,(204943/500000)⟩⟩, .regular ⟨.polynomial 50,[9, 539, 531],⟨areaIndex (1,2,3),true,(57619/200000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(57619/200000)⟩, ⟨areaIndex (0,2,4),true,(204943/500000)⟩, ⟨areaIndex (2,3,5),true,(704089/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(726663/1000000)⟩, ⟨areaIndex (0,7,8),true,(126813/1000000)⟩, ⟨areaIndex (1,2,8),true,(193477/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(109459/500000)⟩, ⟨areaIndex (0,5,7),true,(98739/1000000)⟩, ⟨areaIndex (4,5,7),false,(252611/500000)⟩,
   ⟨areaIndex (3,5,7),false,(123033/200000)⟩, ⟨areaIndex (1,2,7),true,(20419/200000)⟩, ⟨areaIndex (0,3,7),false,(74801/125000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 39,[5, 538, 527],⟨areaIndex (1,2,4),true,(379477/1000000)⟩⟩, .regular ⟨.polynomial 41,[528, 46, 16],⟨areaIndex (2,4,5),true,(98081/250000)⟩⟩,
   .regular ⟨.polynomial 42,[530, 525, 20],⟨areaIndex (2,4,9),true,(4948/15625)⟩⟩, .regular ⟨.polynomial 57,[20, 45, 19],⟨areaIndex (3,5,7),true,(82679/250000)⟩⟩,
   .regular ⟨.polynomial 44,[21, 45, 516],⟨areaIndex (3,5,9),true,(5543/15625)⟩⟩, .regular ⟨.polynomial 45,[20, 519, 21],⟨areaIndex (4,5,7),true,(32651/100000)⟩⟩,
   .regular ⟨.polynomial 51,[21, 54, 518],⟨areaIndex (4,5,9),true,(173029/500000)⟩⟩, .regular ⟨.polynomial 1,[10, 535, 8, 539, 26],⟨areaIndex (0,2,7),true,(17393/100000)⟩⟩,
   .regular ⟨.polynomial 52,[8, 536, 7, 540, 27],⟨areaIndex (1,2,7),true,(102161/1000000)⟩⟩, .regular ⟨.polynomial 2,[11, 537, 541, 7, 28],⟨areaIndex (2,5,7),true,(41947/250000)⟩⟩,
   .regular ⟨.polynomial 3,[56, 39, 565, 12, 518],⟨areaIndex (3,5,8),true,(55787/500000)⟩⟩, .regular ⟨.polynomial 4,[549, 8, 548, 538, 514],⟨areaIndex (4,8,9),true,(123791/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(123791/1000000)⟩, ⟨areaIndex (3,5,8),true,(55787/500000)⟩, ⟨areaIndex (2,5,7),true,(41947/250000)⟩,
   ⟨areaIndex (1,2,7),true,(102161/1000000)⟩, ⟨areaIndex (0,2,7),true,(17393/100000)⟩, ⟨areaIndex (4,5,9),true,(173029/500000)⟩,
   ⟨areaIndex (4,5,7),true,(32651/100000)⟩, ⟨areaIndex (3,5,9),true,(5543/15625)⟩, ⟨areaIndex (3,5,7),true,(82679/250000)⟩,
   ⟨areaIndex (2,4,9),true,(4948/15625)⟩, ⟨areaIndex (2,4,5),true,(98081/250000)⟩, ⟨areaIndex (1,2,4),true,(379477/1000000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 46,[574, 14, 58, 34, 513],⟨areaIndex (0,2,5),true,(99047/1000000)⟩⟩, .regular ⟨.polynomial 47,[0, 534, 566, 15, 33],⟨areaIndex (0,3,5),true,(28173/250000)⟩⟩,
   .regular ⟨.polynomial 59,[4, 569, 30, 17, 538, 0, 25],⟨areaIndex (2,5,8),true,(17017/100000)⟩⟩, .regular ⟨.polynomial 53,[45, 29, 536, 21, 13, 570, 474],⟨areaIndex (0,4,8),true,(1532/15625)⟩⟩,
   .regular ⟨.polynomial 9,[551, 17, 562, 15, 52, 544, 41],⟨areaIndex (0,1,7),true,(35237/200000)⟩⟩, .regular ⟨.polynomial 58,[13, 544, 33, 47, 6, 545, 37],⟨areaIndex (3,7,8),true,(57547/500000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 15, 530, 48, 13, 545, 38],⟨areaIndex (3,8,9),true,(150401/1000000)⟩⟩, .regular ⟨.polynomial 54,[49, 57, 547, 14, 551, 12, 43],⟨areaIndex (3,4,7),true,(18919/125000)⟩⟩,
   .regular ⟨.polynomial 13,[20, 36, 561, 544, 42, 2, 479],⟨areaIndex (1,7,8),true,(17463/125000)⟩⟩, .regular ⟨.polynomial 14,[562, 567, 7, 556, 583, 537, 531],⟨areaIndex (5,7,9),true,(100257/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[25, 534, 8, 544, 9, 3, 481],⟨areaIndex (0,8,9),true,(62799/500000)⟩⟩, .regular ⟨.polynomial 16,[6, 569, 558],⟨areaIndex (0,1,9),true,(72437/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(72437/200000)⟩, ⟨areaIndex (0,8,9),true,(62799/500000)⟩, ⟨areaIndex (5,7,9),true,(100257/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(17463/125000)⟩, ⟨areaIndex (3,4,7),true,(18919/125000)⟩, ⟨areaIndex (3,8,9),true,(150401/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(57547/500000)⟩, ⟨areaIndex (0,1,7),true,(35237/200000)⟩, ⟨areaIndex (0,4,8),true,(1532/15625)⟩,
   ⟨areaIndex (2,5,8),true,(17017/100000)⟩, ⟨areaIndex (0,3,5),true,(28173/250000)⟩, ⟨areaIndex (0,2,5),true,(99047/1000000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 17,[30, 8, 551],⟨areaIndex (0,2,4),true,(204983/500000)⟩⟩, .regular ⟨.polynomial 55,[9, 29, 539],⟨areaIndex (0,4,7),true,(317861/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 3, 14],⟨areaIndex (0,4,9),true,(347437/1000000)⟩⟩, .regular ⟨.polynomial 56,[18, 567, 559],⟨areaIndex (1,2,3),true,(288161/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 563, 539],⟨areaIndex (1,8,9),true,(40713/125000)⟩⟩, .regular ⟨.polynomial 21,[561, 557, 9],⟨areaIndex (2,3,4),true,(42169/125000)⟩⟩,
   .regular ⟨.polynomial 49,[562, 554, 12],⟨areaIndex (2,3,8),true,(150547/500000)⟩⟩, .regular ⟨.polynomial 22,[558, 16, 46],⟨areaIndex (2,4,5),true,(392441/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[22, 555, 10],⟨areaIndex (2,5,9),true,(72209/200000)⟩⟩, .regular ⟨.polynomial 26,[48, 21, 545],⟨areaIndex (4,5,9),true,(173031/500000)⟩⟩,
   .regular ⟨.polynomial 27,[2],⟨areaIndex (2,4,9),false,(607559/1000000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (2,5,9),false,(326969/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(326969/500000)⟩, ⟨areaIndex (2,4,9),false,(607559/1000000)⟩, ⟨areaIndex (4,5,9),true,(173031/500000)⟩,
   ⟨areaIndex (2,5,9),true,(72209/200000)⟩, ⟨areaIndex (2,4,5),true,(392441/1000000)⟩, ⟨areaIndex (2,3,8),true,(150547/500000)⟩,
   ⟨areaIndex (2,3,4),true,(42169/125000)⟩, ⟨areaIndex (1,8,9),true,(40713/125000)⟩, ⟨areaIndex (1,2,3),true,(288161/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(347437/1000000)⟩, ⟨areaIndex (0,4,7),true,(317861/1000000)⟩, ⟨areaIndex (0,2,4),true,(204983/500000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 28,[3],⟨areaIndex (4,5,9),false,(127791/200000)⟩⟩, .regular ⟨.polynomial 29,[9],⟨areaIndex (1,2,5),true,(288161/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[40],⟨areaIndex (3,4,5),false,(295911/1000000)⟩⟩, .regular ⟨.polynomial 31,[9],⟨areaIndex (2,4,5),false,(82831/125000)⟩⟩,
   .regular ⟨.polynomial 31,[8],⟨areaIndex (2,3,4),false,(607559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[550, 576, 587, 24, 14, 578],⟨areaIndex (4,7,9),true,(13069/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[550, 11, 597, 48, 28, 44],⟨areaIndex (3,5,8),true,(55809/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[550, 566, 589, 35, 57, 28, 555],⟨areaIndex (5,7,8),true,(52129/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[55, 26, 48, 599, 597, 565, 38],⟨areaIndex (4,5,8),true,(12929/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[547, 565, 583, 584, 607, 31, 598],⟨areaIndex (0,5,8),true,(5947/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[545, 34, 17, 584, 550, 5, 576],⟨areaIndex (2,3,8),false,(71891/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[6, 27, 575, 579, 50, 22],⟨areaIndex (0,2,7),true,(34797/200000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(34797/200000)⟩, ⟨areaIndex (2,3,8),false,(71891/125000)⟩, ⟨areaIndex (0,5,8),true,(5947/62500)⟩,
   ⟨areaIndex (4,5,8),true,(12929/100000)⟩, ⟨areaIndex (5,7,8),true,(52129/500000)⟩, ⟨areaIndex (3,5,8),true,(55809/500000)⟩,
   ⟨areaIndex (4,7,9),true,(13069/100000)⟩, ⟨areaIndex (2,3,4),false,(607559/1000000)⟩, ⟨areaIndex (2,4,5),false,(82831/125000)⟩,
   ⟨areaIndex (3,4,5),false,(295911/1000000)⟩, ⟨areaIndex (1,2,5),true,(288161/1000000)⟩, ⟨areaIndex (4,5,9),false,(127791/200000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[7, 28, 576, 580, 556, 605],⟨areaIndex (0,3,7),false,(9349/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[8, 29, 577, 581, 21, 48],⟨areaIndex (1,2,7),true,(25549/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 30, 578, 582, 509, 571],⟨areaIndex (3,5,7),false,(615093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 31, 579, 583, 11, 12],⟨areaIndex (4,5,7),false,(505079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[5, 34, 576, 584, 39, 38, 6],⟨areaIndex (0,5,7),true,(98767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 9, 35, 10, 56, 40, 5],⟨areaIndex (0,2,8),true,(109513/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 10, 568, 9, 53, 16, 4],⟨areaIndex (1,2,8),true,(193673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[18, 567, 43, 10, 29, 2, 601],⟨areaIndex (0,7,8),true,(25369/200000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 580],⟨areaIndex (0,2,3),true,(145339/200000)⟩⟩, .regular ⟨.polynomial 33,[581, 13],⟨areaIndex (2,3,5),true,(176027/250000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 42, 585],⟨areaIndex (0,2,4),true,(205037/500000)⟩⟩, .regular ⟨.polynomial 50,[9, 599, 591],⟨areaIndex (1,2,3),true,(72049/250000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(72049/250000)⟩, ⟨areaIndex (0,2,4),true,(205037/500000)⟩, ⟨areaIndex (2,3,5),true,(176027/250000)⟩,
   ⟨areaIndex (0,2,3),true,(145339/200000)⟩, ⟨areaIndex (0,7,8),true,(25369/200000)⟩, ⟨areaIndex (1,2,8),true,(193673/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(109513/500000)⟩, ⟨areaIndex (0,5,7),true,(98767/1000000)⟩, ⟨areaIndex (4,5,7),false,(505079/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(615093/1000000)⟩, ⟨areaIndex (1,2,7),true,(25549/250000)⟩, ⟨areaIndex (0,3,7),false,(9349/15625)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 39,[5, 598, 587],⟨areaIndex (1,2,4),true,(379673/1000000)⟩⟩, .regular ⟨.polynomial 41,[588, 46, 16],⟨areaIndex (2,4,5),true,(19623/50000)⟩⟩,
   .regular ⟨.polynomial 42,[590, 585, 20],⟨areaIndex (2,4,9),true,(31669/100000)⟩⟩, .regular ⟨.polynomial 57,[20, 45, 19],⟨areaIndex (3,5,7),true,(33097/100000)⟩⟩,
   .regular ⟨.polynomial 44,[21, 45, 576],⟨areaIndex (3,5,9),true,(355019/1000000)⟩⟩, .regular ⟨.polynomial 51,[20, 53, 577],⟨areaIndex (4,5,9),true,(346081/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[8, 594, 598, 4, 25],⟨areaIndex (2,5,7),true,(167853/1000000)⟩⟩, .regular ⟨.polynomial 3,[53, 36, 622, 9, 575],⟨areaIndex (3,5,8),true,(5581/50000)⟩⟩,
   .regular ⟨.polynomial 46,[630, 10, 54, 30, 569],⟨areaIndex (0,2,5),true,(99081/1000000)⟩⟩, .regular ⟨.polynomial 47,[0, 590, 622, 11, 29],⟨areaIndex (0,3,5),true,(28181/250000)⟩⟩,
   .regular ⟨.polynomial 59,[3, 625, 26, 13, 594, 0, 21],⟨areaIndex (2,5,8),true,(85117/500000)⟩⟩, .regular ⟨.polynomial 9,[606, 12, 617, 10, 47, 599, 36],⟨areaIndex (0,1,7),true,(22041/125000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(22041/125000)⟩, ⟨areaIndex (2,5,8),true,(85117/500000)⟩, ⟨areaIndex (0,3,5),true,(28181/250000)⟩,
   ⟨areaIndex (0,2,5),true,(99081/1000000)⟩, ⟨areaIndex (3,5,8),true,(5581/50000)⟩, ⟨areaIndex (2,5,7),true,(167853/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(346081/1000000)⟩, ⟨areaIndex (3,5,9),true,(355019/1000000)⟩, ⟨areaIndex (3,5,7),true,(33097/100000)⟩,
   ⟨areaIndex (2,4,9),true,(31669/100000)⟩, ⟨areaIndex (2,4,5),true,(19623/50000)⟩, ⟨areaIndex (1,2,4),true,(379673/1000000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 58,[8, 599, 28, 42, 4, 600, 32],⟨areaIndex (3,7,8),true,(115193/1000000)⟩⟩, .regular ⟨.polynomial 10,[5, 10, 585, 43, 8, 600, 33],⟨areaIndex (3,8,9),true,(37629/250000)⟩⟩,
   .regular ⟨.polynomial 54,[44, 52, 602, 9, 606, 8, 38],⟨areaIndex (3,4,7),true,(151427/1000000)⟩⟩, .regular ⟨.polynomial 13,[15, 31, 616, 599, 37, 2, 534],⟨areaIndex (1,7,8),true,(13977/100000)⟩⟩,
   .regular ⟨.polynomial 15,[19, 588, 6, 598, 7, 2, 535],⟨areaIndex (0,8,9),true,(125629/1000000)⟩⟩, .regular ⟨.polynomial 16,[5, 623, 612],⟨areaIndex (0,1,9),true,(45291/125000)⟩⟩,
   .regular ⟨.polynomial 60,[633, 22, 5],⟨areaIndex (0,3,7),true,(167519/500000)⟩⟩, .regular ⟨.polynomial 61,[634, 2, 5],⟨areaIndex (0,3,9),true,(73829/200000)⟩⟩,
   .regular ⟨.polynomial 62,[618, 4, 594],⟨areaIndex (1,4,7),true,(32577/100000)⟩⟩, .regular ⟨.polynomial 20,[5, 616, 592],⟨areaIndex (1,8,9),true,(32577/100000)⟩⟩,
   .regular ⟨.polynomial 21,[614, 610, 7],⟨areaIndex (2,3,4),true,(337427/1000000)⟩⟩, .regular ⟨.polynomial 49,[615, 607, 10],⟨areaIndex (2,3,8),true,(301193/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(301193/1000000)⟩, ⟨areaIndex (2,3,4),true,(337427/1000000)⟩, ⟨areaIndex (1,8,9),true,(32577/100000)⟩,
   ⟨areaIndex (1,4,7),true,(32577/100000)⟩, ⟨areaIndex (0,3,9),true,(73829/200000)⟩, ⟨areaIndex (0,3,7),true,(167519/500000)⟩,
   ⟨areaIndex (0,1,9),true,(45291/125000)⟩, ⟨areaIndex (0,8,9),true,(125629/1000000)⟩, ⟨areaIndex (1,7,8),true,(13977/100000)⟩,
   ⟨areaIndex (3,4,7),true,(151427/1000000)⟩, ⟨areaIndex (3,8,9),true,(37629/250000)⟩, ⟨areaIndex (3,7,8),true,(115193/1000000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 22,[611, 13, 39],⟨areaIndex (2,4,5),true,(98131/250000)⟩⟩, .regular ⟨.polynomial 31,[0],⟨areaIndex (2,3,4),false,(151869/250000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(151869/250000)⟩, ⟨areaIndex (2,4,5),true,(98131/250000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(45291/125000)⟩, ⟨areaIndex (0,2,3),true,(145339/200000)⟩,
   ⟨areaIndex (0,3,7),true,(167519/500000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(73829/200000)⟩,
   ⟨areaIndex (1,2,4),true,(379673/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(32577/100000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,8,9),true,(32577/100000)⟩, ⟨areaIndex (2,3,4),true,(337427/1000000)⟩, ⟨areaIndex (2,3,4),false,(151869/250000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(301193/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩]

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
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hb42 := replayFast_sound hs hx hr hb41 steps41_checked
  have hb43 := replayFast_sound hs hx hr hb42 steps42_checked
  have hb44 := replayFast_sound hs hx hr hb43 steps43_checked
  have hb45 := replayFast_sound hs hx hr hb44 steps44_checked
  have hb46 := replayFast_sound hs hx hr hb45 steps45_checked
  have hb47 := replayFast_sound hs hx hr hb46 steps46_checked
  have hb48 := replayFast_sound hs hx hr hb47 steps47_checked
  have hb49 := replayFast_sound hs hx hr hb48 steps48_checked
  have hsub : exported.all (state48.contains) = true := by decide +kernel
  intro e he
  exact hb49 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmppmmmStage1
