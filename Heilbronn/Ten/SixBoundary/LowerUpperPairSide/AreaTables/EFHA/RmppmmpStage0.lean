module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmppmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmppmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((601/5000),(15741/25000)), ((21141/200000),(488559/1000000)), ((501951/1000000),(219713/250000)), ((83193/200000),(887207/1000000)), ((501951/1000000),(219713/250000)), ((1533/3125),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((81339/200000),(786351/1000000)), ((262451/500000),(907/1000)), ((105713/1000000),(278857/500000)), ((5214/15625),(845973/1000000)), ((71/100),(1)), ((60101/500000),(696937/1000000))]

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
   Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (3,5,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (5,8,9) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) false, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(104366233627/125000000000)⟩, ⟨areaIndex (3,4,5),false,(28749898247/50000000000)⟩, ⟨areaIndex (2,4,5),false,(219713/250000)⟩,
   ⟨areaIndex (2,3,5),false,(943383440857/1000000000000)⟩, ⟨areaIndex (2,3,4),false,(498049/1000000)⟩, ⟨areaIndex (1,4,5),false,(219713/250000)⟩,
   ⟨areaIndex (1,3,5),false,(197615443187/200000000000)⟩, ⟨areaIndex (1,3,4),false,(72947053261/100000000000)⟩, ⟨areaIndex (1,2,4),false,(773147/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(966517487/1250000000)⟩, ⟨areaIndex (0,3,5),false,(4399/5000)⟩, ⟨areaIndex (0,2,5),false,(966517487/1250000000)⟩,
   ⟨areaIndex (0,2,4),false,(219713/250000)⟩, ⟨areaIndex (0,1,4),false,(18357577113/25000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(21250101753/50000000000)⟩,
   ⟨areaIndex (2,3,4),true,(30287/250000)⟩, ⟨areaIndex (1,5,9),true,(279/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(937773243/3125000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(90823188279/200000000000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(501951/1000000)⟩, ⟨areaIndex (0,2,3),true,(53731907503/200000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(6058553573/40000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (104366233627/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (28749898247/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (219713/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (943383440857/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (498049/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (219713/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (197615443187/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (72947053261/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (773147/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (966517487/1250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (4399/5000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (966517487/1250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (219713/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (18357577113/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (21250101753/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (30287/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (937773243/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (90823188279/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (501951/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (53731907503/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (6058553573/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 4 2 5 8 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 8 1 2 4 5

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 4 0 3 5 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 4 0 5 7 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 5 0 3 4 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 5 0 2 4 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 5 1 2 4 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 3 5 1 4 7 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 3 5 2 4 7 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 3 7 2 4 5 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 5 7 2 3 4 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,3,4,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,3,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,4,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,2,4,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,3,4,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,4,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,4,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (2,5,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (2,5,8,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (3,4,5,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (4,5,7,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def terms33 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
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

def terms35 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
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

def relation38 : Relation := .fan (0,4,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (0,5,7) 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (1,4,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (1,5,7) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (2,5,9) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (3,4,5) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (3,4,8) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (4,8,9) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨4,2,5,7,8⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 0 7 2 3 5 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 2 5 0 3 4 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 2 5 0 4 8 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 4 8 0 1 3 5

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 4 9 1 3 5 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 5 8 2 3 4 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 5 9 2 4 7 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (0,5,8,9)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (1,4,5,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (0,2,4) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (0,3,5) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (0,4,5) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (0,5,9) 8

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .fan (2,3,5) 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (4,5,9) 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨3,2,4,8,9⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 3 7 0 4 5 9

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 4 7 2 3 5 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (2,3,5,8)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (4,7,8,9)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨2,4,5,8,9⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def terms73 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause73 : Clause := [(terms73.index facts).getD []]

theorem clause73_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause73).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms73 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms73,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation74 : Relation := .fan (2,5,7) 8

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 2 8 3 4 5 9

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 7 8 2 3 4 9

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (3,4,7,8)

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .fan (2,4,8) 7

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨2,3,4,5,8⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .plucker ⟨5,3,4,7,9⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .plucker ⟨7,3,4,5,9⟩

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .plucker ⟨8,3,4,5,9⟩

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨9,2,3,5,7⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .six 2 7 3 4 5 9

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .six 3 9 2 4 5 7

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .six 3 9 2 4 5 8

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .six 3 9 2 4 7 8

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .six 4 7 2 3 5 8

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .six 4 7 2 5 8 9

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .six 4 8 2 5 7 9

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .six 5 7 2 4 8 9

def clause101 : Clause := [(relation101.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   clause33_holds S hbox hs,
   clause34_holds S hbox hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   clause73_holds S hs,
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 32, 20],⟨areaIndex (2,5,7),false,(173213/250000)⟩⟩, .regular ⟨.polynomial 1,[65, 56, 63, 59, 14],⟨areaIndex (0,2,5),true,(98907/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[66, 35, 0, 49, 14],⟨areaIndex (1,2,5),true,(104837/1000000)⟩⟩, .regular ⟨.polynomial 3,[39, 31, 37, 36, 6],⟨areaIndex (2,4,9),true,(26061/250000)⟩⟩,
   .regular ⟨.polynomial 4,[63, 28, 61, 38, 8],⟨areaIndex (0,3,9),true,(102263/1000000)⟩⟩, .regular ⟨.polynomial 5,[50, 28, 49, 31, 6],⟨areaIndex (1,3,7),true,(118573/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[41, 30, 40, 33, 10],⟨areaIndex (3,5,9),true,(131457/1000000)⟩⟩, .regular ⟨.polynomial 7,[49, 39, 48, 40, 15],⟨areaIndex (4,5,7),true,(14947/125000)⟩⟩,
   .regular ⟨.polynomial 8,[70, 41, 63, 5, 13],⟨areaIndex (0,2,5),true,(667/6250)⟩⟩, .regular ⟨.polynomial 9,[42, 25, 38, 1, 8],⟨areaIndex (4,5,8),true,(27301/250000)⟩⟩,
   .regular ⟨.polynomial 10,[39, 62, 24, 68, 38, 63, 19],⟨areaIndex (2,8,9),true,(127487/1000000)⟩⟩, .regular ⟨.polynomial 11,[58, 61, 44, 71, 8, 64, 16],⟨areaIndex (0,2,8),true,(14257/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(14257/125000)⟩, ⟨areaIndex (2,8,9),true,(127487/1000000)⟩, ⟨areaIndex (4,5,8),true,(27301/250000)⟩,
   ⟨areaIndex (0,2,5),true,(667/6250)⟩, ⟨areaIndex (4,5,7),true,(14947/125000)⟩, ⟨areaIndex (3,5,9),true,(131457/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(118573/1000000)⟩, ⟨areaIndex (0,3,9),true,(102263/1000000)⟩, ⟨areaIndex (2,4,9),true,(26061/250000)⟩,
   ⟨areaIndex (1,2,5),true,(104837/1000000)⟩, ⟨areaIndex (0,2,5),true,(98907/1000000)⟩, ⟨areaIndex (2,5,7),false,(173213/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[68, 44, 35, 70, 63, 48, 14],⟨areaIndex (0,3,7),true,(121099/1000000)⟩⟩, .regular ⟨.polynomial 13,[64, 9, 28, 71, 62, 45, 15],⟨areaIndex (0,7,9),true,(115733/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[71, 43, 39, 5, 67, 49, 16],⟨areaIndex (0,3,8),true,(13547/125000)⟩⟩, .regular ⟨.polynomial 15,[73, 38, 47, 71, 69, 50, 16],⟨areaIndex (0,2,7),true,(3901/20000)⟩⟩,
   .regular ⟨.polynomial 16,[63, 39, 48, 60, 57, 51, 17],⟨areaIndex (1,2,7),true,(187313/1000000)⟩⟩, .regular ⟨.polynomial 17,[58, 10, 35, 61, 57, 40, 18],⟨areaIndex (1,7,9),true,(27967/200000)⟩⟩,
   .regular ⟨.polynomial 18,[50, 40, 37, 53, 49, 41, 19],⟨areaIndex (2,7,8),true,(64453/500000)⟩⟩, .regular ⟨.polynomial 19,[52, 40, 47, 45, 15, 42, 19],⟨areaIndex (2,3,7),true,(11999/100000)⟩⟩,
   .regular ⟨.polynomial 20,[44, 50, 16, 43, 54, 12, 24],⟨areaIndex (5,7,9),true,(9389/100000)⟩⟩, .regular ⟨.polynomial 21,[8, 75, 47],⟨areaIndex (0,3,4),true,(307099/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 72, 44],⟨areaIndex (0,3,5),true,(36797/125000)⟩⟩, .regular ⟨.polynomial 23,[76, 73, 13],⟨areaIndex (0,4,5),true,(73801/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(73801/250000)⟩, ⟨areaIndex (0,3,5),true,(36797/125000)⟩, ⟨areaIndex (0,3,4),true,(307099/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(9389/100000)⟩, ⟨areaIndex (2,3,7),true,(11999/100000)⟩, ⟨areaIndex (2,7,8),true,(64453/500000)⟩,
   ⟨areaIndex (1,7,9),true,(27967/200000)⟩, ⟨areaIndex (1,2,7),true,(187313/1000000)⟩, ⟨areaIndex (0,2,7),true,(3901/20000)⟩,
   ⟨areaIndex (0,3,8),true,(13547/125000)⟩, ⟨areaIndex (0,7,9),true,(115733/1000000)⟩, ⟨areaIndex (0,3,7),true,(121099/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[78, 10, 42],⟨areaIndex (0,4,9),true,(301733/1000000)⟩⟩, .regular ⟨.polynomial 25,[8, 66, 57],⟨areaIndex (1,2,4),true,(373313/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[20, 67, 52],⟨areaIndex (1,3,4),true,(304573/1000000)⟩⟩, .regular ⟨.polynomial 27,[68, 9, 45],⟨areaIndex (1,4,9),true,(65167/200000)⟩⟩,
   .regular ⟨.polynomial 28,[60, 9, 47],⟨areaIndex (2,4,8),true,(157453/500000)⟩⟩, .regular ⟨.polynomial 29,[58, 10, 45],⟨areaIndex (2,5,7),true,(157453/500000)⟩⟩,
   .regular ⟨.polynomial 30,[59, 19, 44],⟨areaIndex (2,5,9),true,(313487/1000000)⟩⟩, .regular ⟨.polynomial 31,[57, 54, 23],⟨areaIndex (3,4,5),true,(38197/125000)⟩⟩,
   .regular ⟨.polynomial 32,[24, 50, 11],⟨areaIndex (4,5,9),true,(153233/500000)⟩⟩, .regular ⟨.polynomial 33,[66],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 34,[1],⟨areaIndex (2,5,9),false,(346767/500000)⟩⟩, .regular ⟨.polynomial 34,[4],⟨areaIndex (4,5,9),false,(686513/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(686513/1000000)⟩, ⟨areaIndex (2,5,9),false,(346767/500000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (4,5,9),true,(153233/500000)⟩, ⟨areaIndex (3,4,5),true,(38197/125000)⟩, ⟨areaIndex (2,5,9),true,(313487/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(157453/500000)⟩, ⟨areaIndex (2,4,8),true,(157453/500000)⟩, ⟨areaIndex (1,4,9),true,(65167/200000)⟩,
   ⟨areaIndex (1,3,4),true,(304573/1000000)⟩, ⟨areaIndex (1,2,4),true,(373313/1000000)⟩, ⟨areaIndex (0,4,9),true,(301733/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[12],⟨areaIndex (0,2,5),true,(73801/250000)⟩⟩, .regular ⟨.polynomial 36,[5],⟨areaIndex (2,3,5),false,(86803/125000)⟩⟩,
   .regular ⟨.polynomial 37,[71],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,5, false⟩,[51, 71, 93, 23, 50, 48],⟨areaIndex (0,5,7),false,(691393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[49, 30, 90, 93, 103, 13, 84],⟨areaIndex (1,3,8),true,(206281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[50, 31, 91, 94, 102, 82, 80],⟨areaIndex (1,7,8),true,(115371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[2, 58, 90, 92, 101, 77, 22],⟨areaIndex (2,3,8),true,(36203/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[51, 75, 84, 26, 103, 31, 96],⟨areaIndex (0,7,8),true,(23883/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[50, 66, 82, 3, 90, 78, 13],⟨areaIndex (2,8,9),true,(139031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[7, 67, 74, 2, 109, 108, 107],⟨areaIndex (0,1,8),true,(100829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[8, 68, 75, 3, 82, 48],⟨areaIndex (2,4,8),false,(627229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[9, 69, 76, 4, 80, 15],⟨areaIndex (4,5,8),true,(133867/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(133867/1000000)⟩, ⟨areaIndex (2,4,8),false,(627229/1000000)⟩, ⟨areaIndex (0,1,8),true,(100829/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(139031/1000000)⟩, ⟨areaIndex (0,7,8),true,(23883/250000)⟩, ⟨areaIndex (2,3,8),true,(36203/200000)⟩,
   ⟨areaIndex (1,7,8),true,(115371/1000000)⟩, ⟨areaIndex (1,3,8),true,(206281/1000000)⟩, ⟨areaIndex (0,5,7),false,(691393/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(86803/125000)⟩, ⟨areaIndex (0,2,5),true,(73801/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[50, 40, 18, 80, 82, 72, 41],⟨areaIndex (3,7,9),true,(97069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[51, 1, 78, 20, 83, 73, 42],⟨areaIndex (3,8,9),true,(106779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, false⟩,[3, 69, 31, 82, 83, 2],⟨areaIndex (4,5,7),true,(30687/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,7, false⟩,[16, 65, 6, 80, 31, 74, 2],⟨areaIndex (3,7,8),true,(24291/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[17, 66, 7, 81, 85, 19],⟨areaIndex (4,5,8),true,(67079/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[54, 2, 76, 79, 112, 111, 16],⟨areaIndex (0,2,7),true,(62137/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[55, 3, 77, 80, 49, 29, 103],⟨areaIndex (0,7,9),true,(16311/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[56, 4, 78, 81, 98, 27, 92],⟨areaIndex (1,7,9),true,(80371/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,8,9, false⟩,[57, 5, 79, 82, 6, 73, 70],⟨areaIndex (7,8,9),true,(5041/40000)⟩⟩, .regular ⟨.polynomial 38,[111, 2, 75],⟨areaIndex (0,4,9),true,(34911/100000)⟩⟩,
   .regular ⟨.polynomial 39,[108, 14, 74],⟨areaIndex (0,5,7),true,(70383/250000)⟩⟩, .regular ⟨.polynomial 40,[100, 3, 77],⟨areaIndex (1,4,9),true,(173371/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(173371/500000)⟩, ⟨areaIndex (0,5,7),true,(70383/250000)⟩, ⟨areaIndex (0,4,9),true,(34911/100000)⟩,
   ⟨areaIndex (7,8,9),true,(5041/40000)⟩, ⟨areaIndex (1,7,9),true,(80371/500000)⟩, ⟨areaIndex (0,7,9),true,(16311/100000)⟩,
   ⟨areaIndex (0,2,7),true,(62137/200000)⟩, ⟨areaIndex (4,5,8),true,(67079/500000)⟩, ⟨areaIndex (3,7,8),true,(24291/250000)⟩,
   ⟨areaIndex (4,5,7),true,(30687/250000)⟩, ⟨areaIndex (3,8,9),true,(106779/1000000)⟩, ⟨areaIndex (3,7,9),true,(97069/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[98, 18, 76],⟨areaIndex (1,5,7),true,(301371/1000000)⟩⟩, .regular ⟨.polynomial 42,[90, 16, 75],⟨areaIndex (2,5,9),true,(325031/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[88, 85, 11],⟨areaIndex (3,4,5),true,(77187/250000)⟩⟩, .regular ⟨.polynomial 44,[89, 11, 82],⟨areaIndex (3,4,8),true,(70791/250000)⟩⟩,
   .regular ⟨.polynomial 45,[83, 82, 7],⟨areaIndex (4,8,9),true,(12481/40000)⟩⟩, .regular ⟨.polynomial 3,[101, 3, 99, 98, 27],⟨areaIndex (2,4,9),true,(149647/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[125, 90, 44, 100, 27],⟨areaIndex (0,3,9),true,(34997/200000)⟩⟩, .regular ⟨.polynomial 6,[102, 91, 101, 4, 28],⟨areaIndex (3,5,9),true,(111501/500000)⟩⟩,
   .regular ⟨.polynomial 46,[101, 92, 2, 5, 32],⟨areaIndex (2,3,4),true,(32263/200000)⟩⟩, .regular ⟨.polynomial 47,[102, 88, 101, 16, 22],⟨areaIndex (4,5,7),true,(122791/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[103, 2, 8, 7, 32],⟨areaIndex (4,5,9),true,(367377/1000000)⟩⟩, .regular ⟨.polynomial 49,[104, 85, 100, 0, 36],⟨areaIndex (4,5,8),true,(71163/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(71163/500000)⟩, ⟨areaIndex (4,5,9),true,(367377/1000000)⟩, ⟨areaIndex (4,5,7),true,(122791/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(32263/200000)⟩, ⟨areaIndex (3,5,9),true,(111501/500000)⟩, ⟨areaIndex (0,3,9),true,(34997/200000)⟩,
   ⟨areaIndex (2,4,9),true,(149647/1000000)⟩, ⟨areaIndex (4,8,9),true,(12481/40000)⟩, ⟨areaIndex (3,4,8),true,(70791/250000)⟩,
   ⟨areaIndex (3,4,5),true,(77187/250000)⟩, ⟨areaIndex (2,5,9),true,(325031/1000000)⟩, ⟨areaIndex (1,5,7),true,(301371/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 10,[101, 14, 86, 130, 10, 125, 81],⟨areaIndex (2,8,9),true,(141457/1000000)⟩⟩, .regular ⟨.polynomial 50,[5, 19, 11, 60, 107, 14, 35],⟨areaIndex (0,7,9),true,(48539/250000)⟩⟩,
   .regular ⟨.polynomial 12,[51, 106, 97, 132, 15, 5, 76],⟨areaIndex (0,3,7),true,(67971/500000)⟩⟩, .regular ⟨.polynomial 14,[53, 104, 11, 38, 128, 110, 77],⟨areaIndex (0,3,8),true,(21573/125000)⟩⟩,
   .regular ⟨.polynomial 51,[54, 14, 100, 39, 9, 109, 38],⟨areaIndex (0,4,9),true,(358153/1000000)⟩⟩, .regular ⟨.polynomial 52,[130, 15, 12, 40, 0, 106, 79],⟨areaIndex (0,8,9),true,(88551/500000)⟩⟩,
   .regular ⟨.polynomial 16,[52, 101, 110, 122, 119, 113, 79],⟨areaIndex (1,2,7),true,(202567/1000000)⟩⟩, .regular ⟨.polynomial 19,[112, 30, 17, 105, 13, 102, 43],⟨areaIndex (2,3,7),true,(16243/100000)⟩⟩,
   .regular ⟨.polynomial 53,[143, 8, 124, 133, 142, 16, 90],⟨areaIndex (1,4,8),true,(102437/1000000)⟩⟩, .regular ⟨.polynomial 54,[125, 99, 104, 21, 20, 105, 45],⟨areaIndex (1,3,7),true,(29863/200000)⟩⟩,
   .regular ⟨.polynomial 20,[106, 52, 16, 105, 116, 12, 43],⟨areaIndex (5,7,9),true,(89253/500000)⟩⟩, .regular ⟨.polynomial 55,[14, 97, 107, 112, 117, 11, 49],⟨areaIndex (3,5,8),true,(120547/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(120547/1000000)⟩, ⟨areaIndex (5,7,9),true,(89253/500000)⟩, ⟨areaIndex (1,3,7),true,(29863/200000)⟩,
   ⟨areaIndex (1,4,8),true,(102437/1000000)⟩, ⟨areaIndex (2,3,7),true,(16243/100000)⟩, ⟨areaIndex (1,2,7),true,(202567/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(88551/500000)⟩, ⟨areaIndex (0,4,9),true,(358153/1000000)⟩, ⟨areaIndex (0,3,8),true,(21573/125000)⟩,
   ⟨areaIndex (0,3,7),true,(67971/500000)⟩, ⟨areaIndex (0,7,9),true,(48539/250000)⟩, ⟨areaIndex (2,8,9),true,(141457/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 56,[116, 98, 103, 22, 55, 1, 48],⟨areaIndex (2,7,8),true,(13851/100000)⟩⟩, .regular ⟨.polynomial 21,[10, 139, 111],⟨areaIndex (0,3,4),true,(160971/500000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 136, 2],⟨areaIndex (0,3,5),true,(386131/1000000)⟩⟩, .regular ⟨.polynomial 23,[140, 137, 15],⟨areaIndex (0,4,5),true,(164163/500000)⟩⟩,
   .regular ⟨.polynomial 24,[142, 14, 106],⟨areaIndex (0,4,9),true,(95039/250000)⟩⟩, .regular ⟨.polynomial 57,[139, 11, 103],⟨areaIndex (0,5,9),true,(181551/500000)⟩⟩,
   .regular ⟨.polynomial 58,[9, 128, 18],⟨areaIndex (1,4,5),true,(337763/1000000)⟩⟩, .regular ⟨.polynomial 28,[123, 6, 110],⟨areaIndex (2,4,8),true,(32451/100000)⟩⟩,
   .regular ⟨.polynomial 29,[121, 7, 108],⟨areaIndex (2,5,7),true,(32451/100000)⟩⟩, .regular ⟨.polynomial 30,[122, 20, 107],⟨areaIndex (2,5,9),true,(327457/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[120, 117, 24],⟨areaIndex (3,4,5),true,(308791/1000000)⟩⟩, .regular ⟨.polynomial 32,[25, 113, 12],⟨areaIndex (4,5,9),true,(394297/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(394297/1000000)⟩, ⟨areaIndex (3,4,5),true,(308791/1000000)⟩, ⟨areaIndex (2,5,9),true,(327457/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(32451/100000)⟩, ⟨areaIndex (2,4,8),true,(32451/100000)⟩, ⟨areaIndex (1,4,5),true,(337763/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(181551/500000)⟩, ⟨areaIndex (0,4,9),true,(95039/250000)⟩, ⟨areaIndex (0,4,5),true,(164163/500000)⟩,
   ⟨areaIndex (0,3,5),true,(386131/1000000)⟩, ⟨areaIndex (0,3,4),true,(160971/500000)⟩, ⟨areaIndex (2,7,8),true,(13851/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 34,[0],⟨areaIndex (2,5,9),false,(605703/1000000)⟩⟩, .regular ⟨.polynomial 34,[3],⟨areaIndex (4,5,9),false,(672543/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[10],⟨areaIndex (0,2,5),true,(164163/500000)⟩⟩, .regular ⟨.polynomial 36,[4],⟨areaIndex (2,3,5),false,(691209/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[31],⟨areaIndex (2,4,5),false,(167737/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[61, 117, 57, 151, 160, 136, 21],⟨areaIndex (2,3,8),true,(212999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,4,5, false⟩,[110, 134, 143, 23, 11, 135],⟨areaIndex (4,5,7),true,(31027/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[110, 129, 144, 21, 57, 27, 156],⟨areaIndex (0,7,8),true,(6509/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[4, 20, 133, 2, 5, 17],⟨areaIndex (0,5,8),true,(27303/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[5, 21, 134, 3, 36, 4],⟨areaIndex (2,4,8),false,(34867/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[6, 22, 135, 4, 139, 11],⟨areaIndex (4,5,8),true,(8129/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,5, false⟩,[6, 4, 14, 139, 118, 116],⟨areaIndex (0,5,7),false,(343737/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(343737/500000)⟩, ⟨areaIndex (4,5,8),true,(8129/50000)⟩, ⟨areaIndex (2,4,8),false,(34867/62500)⟩,
   ⟨areaIndex (0,5,8),true,(27303/250000)⟩, ⟨areaIndex (0,7,8),true,(6509/62500)⟩, ⟨areaIndex (4,5,7),true,(31027/250000)⟩,
   ⟨areaIndex (2,3,8),true,(212999/1000000)⟩, ⟨areaIndex (2,4,5),false,(167737/200000)⟩, ⟨areaIndex (2,3,5),false,(691209/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(164163/500000)⟩, ⟨areaIndex (4,5,9),false,(672543/1000000)⟩, ⟨areaIndex (2,5,9),false,(605703/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 5, 15, 140, 142, 132, 40],⟨areaIndex (3,7,9),true,(21483/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, false⟩,[8, 2, 138, 17, 43, 15],⟨areaIndex (2,8,9),true,(2239/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[9, 3, 139, 18, 144, 134, 42],⟨areaIndex (3,8,9),true,(143301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, false⟩,[5, 130, 26, 143, 144, 4],⟨areaIndex (4,5,7),true,(35699/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,7, false⟩,[15, 126, 2, 141, 32, 135, 3],⟨areaIndex (3,7,8),true,(105873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[16, 127, 3, 142, 146, 17],⟨areaIndex (4,5,8),true,(167097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[115, 2, 137, 140, 173, 172, 15],⟨areaIndex (0,2,7),true,(158021/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[116, 3, 138, 141, 48, 26, 25],⟨areaIndex (0,7,9),true,(47719/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,8,9, false⟩,[117, 4, 139, 142, 5, 51, 130],⟨areaIndex (7,8,9),true,(35229/250000)⟩⟩, .regular ⟨.polynomial 59,[2, 171, 149],⟨areaIndex (0,2,4),true,(251021/500000)⟩⟩,
   .regular ⟨.polynomial 60,[42, 13, 34],⟨areaIndex (0,3,5),true,(402343/1000000)⟩⟩, .regular ⟨.polynomial 61,[172, 14, 5],⟨areaIndex (0,4,5),true,(369309/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(369309/1000000)⟩, ⟨areaIndex (0,3,5),true,(402343/1000000)⟩, ⟨areaIndex (0,2,4),true,(251021/500000)⟩,
   ⟨areaIndex (7,8,9),true,(35229/250000)⟩, ⟨areaIndex (0,7,9),true,(47719/200000)⟩, ⟨areaIndex (0,2,7),true,(158021/500000)⟩,
   ⟨areaIndex (4,5,8),true,(167097/1000000)⟩, ⟨areaIndex (3,7,8),true,(105873/1000000)⟩, ⟨areaIndex (4,5,7),true,(35699/250000)⟩,
   ⟨areaIndex (3,8,9),true,(143301/1000000)⟩, ⟨areaIndex (2,8,9),true,(2239/15625)⟩, ⟨areaIndex (3,7,9),true,(21483/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 38,[174, 4, 138],⟨areaIndex (0,4,9),true,(84919/200000)⟩⟩, .regular ⟨.polynomial 62,[16, 43, 135],⟨areaIndex (0,5,9),true,(189657/500000)⟩⟩,
   .regular ⟨.polynomial 63,[20, 151, 38],⟨areaIndex (2,3,5),true,(213273/500000)⟩⟩, .regular ⟨.polynomial 42,[152, 13, 137],⟨areaIndex (2,5,9),true,(20581/62500)⟩⟩,
   .regular ⟨.polynomial 43,[150, 147, 12],⟨areaIndex (3,4,5),true,(82199/250000)⟩⟩, .regular ⟨.polynomial 44,[151, 12, 144],⟨areaIndex (3,4,8),true,(291873/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[14, 144, 43],⟨areaIndex (4,5,9),true,(207151/500000)⟩⟩, .regular ⟨.polynomial 3,[58, 3, 161, 160, 27],⟨areaIndex (2,4,9),true,(85113/500000)⟩⟩,
   .regular ⟨.polynomial 6,[5, 152, 162, 3, 89],⟨areaIndex (3,5,9),true,(57391/250000)⟩⟩, .regular ⟨.polynomial 65,[27, 153, 163, 3, 90],⟨areaIndex (3,8,9),true,(153441/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[163, 154, 2, 5, 32],⟨areaIndex (2,3,4),true,(179187/1000000)⟩⟩, .regular ⟨.polynomial 47,[164, 150, 163, 17, 25],⟨areaIndex (4,5,7),true,(143549/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(143549/1000000)⟩, ⟨areaIndex (2,3,4),true,(179187/1000000)⟩, ⟨areaIndex (3,8,9),true,(153441/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(57391/250000)⟩, ⟨areaIndex (2,4,9),true,(85113/500000)⟩, ⟨areaIndex (4,5,9),true,(207151/500000)⟩,
   ⟨areaIndex (3,4,8),true,(291873/1000000)⟩, ⟨areaIndex (3,4,5),true,(82199/250000)⟩, ⟨areaIndex (2,5,9),true,(20581/62500)⟩,
   ⟨areaIndex (2,3,5),true,(213273/500000)⟩, ⟨areaIndex (0,5,9),true,(189657/500000)⟩, ⟨areaIndex (0,4,9),true,(84919/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 66,[33, 48, 13, 161, 32],⟨areaIndex (0,5,8),true,(55697/500000)⟩⟩, .regular ⟨.polynomial 49,[166, 147, 162, 6, 36],⟨areaIndex (4,5,8),true,(170169/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[163, 13, 148, 16, 10, 187, 143],⟨areaIndex (2,8,9),true,(7553/50000)⟩⟩, .regular ⟨.polynomial 14,[49, 164, 9, 36, 188, 12, 34],⟨areaIndex (0,3,8),true,(197259/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[16, 27, 14, 162, 15, 159, 38],⟨areaIndex (0,3,7),true,(170149/1000000)⟩⟩, .regular ⟨.polynomial 19,[170, 28, 13, 163, 9, 160, 39],⟨areaIndex (2,3,7),true,(44979/250000)⟩⟩,
   .regular ⟨.polynomial 68,[9, 170, 14, 164, 172, 6, 38],⟨areaIndex (4,7,9),true,(47253/500000)⟩⟩, .regular ⟨.polynomial 20,[163, 46, 11, 162, 173, 7, 100],⟨areaIndex (5,7,9),true,(48497/250000)⟩⟩,
   .regular ⟨.polynomial 55,[9, 154, 164, 169, 174, 6, 106],⟨areaIndex (3,5,8),true,(134441/1000000)⟩⟩, .regular ⟨.polynomial 56,[173, 155, 160, 17, 49, 1, 43],⟨areaIndex (2,7,8),true,(151997/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[5, 196, 168],⟨areaIndex (0,3,4),true,(356149/1000000)⟩⟩, .regular ⟨.polynomial 22,[7, 10, 2],⟨areaIndex (0,3,5),true,(221547/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(221547/500000)⟩, ⟨areaIndex (0,3,4),true,(356149/1000000)⟩, ⟨areaIndex (2,7,8),true,(151997/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(134441/1000000)⟩, ⟨areaIndex (5,7,9),true,(48497/250000)⟩, ⟨areaIndex (4,7,9),true,(47253/500000)⟩,
   ⟨areaIndex (2,3,7),true,(44979/250000)⟩, ⟨areaIndex (0,3,7),true,(170149/1000000)⟩, ⟨areaIndex (0,3,8),true,(197259/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(7553/50000)⟩, ⟨areaIndex (4,5,8),true,(170169/1000000)⟩, ⟨areaIndex (0,5,8),true,(55697/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 23,[197, 11, 10],⟨areaIndex (0,4,5),true,(374563/1000000)⟩⟩, .regular ⟨.polynomial 69,[43, 174, 4],⟨areaIndex (2,3,5),true,(11011/25000)⟩⟩,
   .regular ⟨.polynomial 28,[178, 4, 165],⟨areaIndex (2,4,8),true,(337997/1000000)⟩⟩, .regular ⟨.polynomial 29,[176, 5, 163],⟨areaIndex (2,5,7),true,(337997/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[177, 13, 162],⟨areaIndex (2,5,9),true,(16853/50000)⟩⟩, .regular ⟨.polynomial 31,[175, 172, 17],⟨areaIndex (3,4,5),true,(329549/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[18, 11, 10],⟨areaIndex (4,5,9),true,(432043/1000000)⟩⟩, .regular ⟨.polynomial 70,[170, 12, 34],⟨areaIndex (4,8,9),true,(164211/500000)⟩⟩,
   .regular ⟨.polynomial 34,[1],⟨areaIndex (2,5,9),false,(567957/1000000)⟩⟩, .regular ⟨.polynomial 34,[4],⟨areaIndex (4,5,9),false,(33147/50000)⟩⟩,
   .regular ⟨.polynomial 35,[9],⟨areaIndex (0,2,5),true,(374563/1000000)⟩⟩, .regular ⟨.polynomial 36,[5],⟨areaIndex (2,3,5),false,(670451/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(670451/1000000)⟩, ⟨areaIndex (0,2,5),true,(374563/1000000)⟩, ⟨areaIndex (4,5,9),false,(33147/50000)⟩,
   ⟨areaIndex (2,5,9),false,(567957/1000000)⟩, ⟨areaIndex (4,8,9),true,(164211/500000)⟩, ⟨areaIndex (4,5,9),true,(432043/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(329549/1000000)⟩, ⟨areaIndex (2,5,9),true,(16853/50000)⟩, ⟨areaIndex (2,5,7),true,(337997/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(337997/1000000)⟩, ⟨areaIndex (2,3,5),true,(11011/25000)⟩, ⟨areaIndex (0,4,5),true,(374563/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 36,[10],⟨areaIndex (3,4,5),false,(13989/25000)⟩⟩, .regular ⟨.polynomial 37,[26],⟨areaIndex (2,4,5),false,(820813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[50, 174, 54, 25, 217, 12, 20],⟨areaIndex (2,3,8),true,(231387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[3, 18, 188, 0, 4, 15],⟨areaIndex (0,5,8),true,(136571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[4, 19, 189, 1, 29, 2],⟨areaIndex (2,4,8),false,(517509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[5, 20, 190, 2, 194, 11],⟨areaIndex (4,5,8),true,(1479/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[4, 30, 14, 194, 196, 186, 33],⟨areaIndex (3,7,9),true,(108473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, false⟩,[5, 1, 192, 16, 35, 14],⟨areaIndex (2,8,9),true,(79041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, false⟩,[3, 183, 22, 196, 197, 2],⟨areaIndex (4,5,7),true,(7897/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,7, false⟩,[12, 179, 1, 194, 27, 188, 2],⟨areaIndex (3,7,8),true,(21953/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,8,9, false⟩,[9, 1, 189, 192, 36, 14, 180],⟨areaIndex (7,8,9),true,(149187/1000000)⟩⟩, .regular ⟨.polynomial 60,[31, 7, 26],⟨areaIndex (0,3,5),true,(468271/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(468271/1000000)⟩, ⟨areaIndex (7,8,9),true,(149187/1000000)⟩, ⟨areaIndex (3,7,8),true,(21953/200000)⟩,
   ⟨areaIndex (4,5,7),true,(7897/50000)⟩, ⟨areaIndex (2,8,9),true,(79041/500000)⟩, ⟨areaIndex (3,7,9),true,(108473/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(1479/8000)⟩, ⟨areaIndex (2,4,8),false,(517509/1000000)⟩, ⟨areaIndex (0,5,8),true,(136571/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(231387/1000000)⟩, ⟨areaIndex (2,4,5),false,(820813/1000000)⟩, ⟨areaIndex (3,4,5),false,(13989/25000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 63,[9, 197, 27],⟨areaIndex (2,3,5),true,(114707/250000)⟩⟩, .regular ⟨.polynomial 42,[198, 5, 183],⟨areaIndex (2,5,9),true,(172041/500000)⟩⟩,
   .regular ⟨.polynomial 43,[196, 193, 5],⟨areaIndex (3,4,5),true,(17197/50000)⟩⟩, .regular ⟨.polynomial 44,[197, 5, 190],⟨areaIndex (3,4,8),true,(59153/200000)⟩⟩,
   .regular ⟨.polynomial 3,[41, 2, 206, 205, 16],⟨areaIndex (2,4,9),true,(188227/1000000)⟩⟩, .regular ⟨.polynomial 71,[26, 3, 0, 202, 15],⟨areaIndex (2,8,9),true,(163013/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[5, 198, 208, 3, 135],⟨areaIndex (3,5,9),true,(121989/500000)⟩⟩, .regular ⟨.polynomial 65,[16, 199, 209, 3, 136],⟨areaIndex (3,8,9),true,(40053/250000)⟩⟩,
   .regular ⟨.polynomial 46,[209, 200, 3, 5, 22],⟨areaIndex (2,3,4),true,(195011/1000000)⟩⟩, .regular ⟨.polynomial 66,[22, 36, 9, 206, 21],⟨areaIndex (0,5,8),true,(140063/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[211, 37, 207, 7, 22],⟨areaIndex (4,5,8),true,(186871/1000000)⟩⟩, .regular ⟨.polynomial 14,[36, 208, 7, 24, 232, 10, 21],⟨areaIndex (0,3,8),true,(45461/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(45461/200000)⟩, ⟨areaIndex (4,5,8),true,(186871/1000000)⟩, ⟨areaIndex (0,5,8),true,(140063/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(195011/1000000)⟩, ⟨areaIndex (3,8,9),true,(40053/250000)⟩, ⟨areaIndex (3,5,9),true,(121989/500000)⟩,
   ⟨areaIndex (2,8,9),true,(163013/1000000)⟩, ⟨areaIndex (2,4,9),true,(188227/1000000)⟩, ⟨areaIndex (3,4,8),true,(59153/200000)⟩,
   ⟨areaIndex (3,4,5),true,(17197/50000)⟩, ⟨areaIndex (2,5,9),true,(172041/500000)⟩, ⟨areaIndex (2,3,5),true,(114707/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 19,[213, 17, 10, 206, 7, 203, 26],⟨areaIndex (2,3,7),true,(188229/1000000)⟩⟩, .regular ⟨.polynomial 68,[6, 213, 11, 207, 215, 16, 25],⟨areaIndex (4,7,9),true,(103479/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[206, 34, 9, 205, 216, 17, 143],⟨areaIndex (5,7,9),true,(51983/250000)⟩⟩, .regular ⟨.polynomial 55,[6, 197, 207, 212, 217, 4, 149],⟨areaIndex (3,5,8),true,(72163/500000)⟩⟩,
   .regular ⟨.polynomial 56,[216, 198, 203, 14, 37, 1, 30],⟨areaIndex (2,7,8),true,(5229/31250)⟩⟩, .regular ⟨.polynomial 22,[5, 7, 1],⟨areaIndex (0,3,5),true,(255847/500000)⟩⟩,
   .regular ⟨.polynomial 23,[239, 8, 7],⟨areaIndex (0,4,5),true,(209967/500000)⟩⟩, .regular ⟨.polynomial 69,[28, 216, 3],⟨areaIndex (2,3,5),true,(468713/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[220, 3, 207],⟨areaIndex (2,4,8),true,(22083/62500)⟩⟩, .regular ⟨.polynomial 29,[218, 4, 205],⟨areaIndex (2,5,7),true,(22083/62500)⟩⟩,
   .regular ⟨.polynomial 30,[219, 16, 204],⟨areaIndex (2,5,9),true,(349013/1000000)⟩⟩, .regular ⟨.polynomial 32,[26, 9, 8],⟨areaIndex (4,5,9),true,(469351/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(469351/1000000)⟩, ⟨areaIndex (2,5,9),true,(349013/1000000)⟩, ⟨areaIndex (2,5,7),true,(22083/62500)⟩,
   ⟨areaIndex (2,4,8),true,(22083/62500)⟩, ⟨areaIndex (2,3,5),true,(468713/1000000)⟩, ⟨areaIndex (0,4,5),true,(209967/500000)⟩,
   ⟨areaIndex (0,3,5),true,(255847/500000)⟩, ⟨areaIndex (2,7,8),true,(5229/31250)⟩, ⟨areaIndex (3,5,8),true,(72163/500000)⟩,
   ⟨areaIndex (5,7,9),true,(51983/250000)⟩, ⟨areaIndex (4,7,9),true,(103479/1000000)⟩, ⟨areaIndex (2,3,7),true,(188229/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 70,[211, 10, 25],⟨areaIndex (4,8,9),true,(172833/500000)⟩⟩, .regular ⟨.polynomial 34,[1],⟨areaIndex (2,5,9),false,(530649/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[3],⟨areaIndex (4,5,9),false,(650987/1000000)⟩⟩, .regular ⟨.polynomial 35,[8],⟨areaIndex (0,2,5),true,(209967/500000)⟩⟩,
   .regular ⟨.polynomial 36,[25],⟨areaIndex (2,3,5),false,(32803/50000)⟩⟩, .regular ⟨.polynomial 36,[9],⟨areaIndex (3,4,5),false,(531287/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[21],⟨areaIndex (2,4,5),false,(804989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[208, 20, 21, 252, 258, 22, 11],⟨areaIndex (2,3,8),true,(24573/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[3, 16, 229, 0, 4, 14],⟨areaIndex (0,5,8),true,(41229/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[4, 17, 230, 1, 24, 2],⟨areaIndex (2,4,8),false,(97229/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[5, 18, 231, 2, 235, 31],⟨areaIndex (4,5,8),true,(201427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[4, 38, 13, 235, 237, 227, 28],⟨areaIndex (3,7,9),true,(55221/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(55221/500000)⟩, ⟨areaIndex (4,5,8),true,(201427/1000000)⟩, ⟨areaIndex (2,4,8),false,(97229/200000)⟩,
   ⟨areaIndex (0,5,8),true,(41229/250000)⟩, ⟨areaIndex (2,3,8),true,(24573/100000)⟩, ⟨areaIndex (2,4,5),false,(804989/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(531287/1000000)⟩, ⟨areaIndex (2,3,5),false,(32803/50000)⟩, ⟨areaIndex (0,2,5),true,(209967/500000)⟩,
   ⟨areaIndex (4,5,9),false,(650987/1000000)⟩, ⟨areaIndex (2,5,9),false,(530649/1000000)⟩, ⟨areaIndex (4,8,9),true,(172833/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,9, false⟩,[5, 1, 233, 15, 31, 13],⟨areaIndex (2,8,9),true,(34987/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[6, 2, 234, 16, 6],⟨areaIndex (4,5,8),false,(358661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, false⟩,[4, 225, 21, 238, 29, 34],⟨areaIndex (3,4,7),true,(18777/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, false⟩,[5, 226, 22, 239, 240, 4],⟨areaIndex (4,5,7),true,(5353/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,5,9, true⟩,[6, 227, 23, 240, 17, 13, 222],⟨areaIndex (5,7,9),false,(317361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,7, false⟩,[15, 223, 4, 238, 28, 232, 5],⟨areaIndex (3,7,8),true,(56373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[16, 224, 5, 239, 243, 18],⟨areaIndex (4,5,8),true,(40777/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,5,7, true⟩,[17, 225, 6, 240, 21, 28],⟨areaIndex (5,7,8),true,(24591/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,8,9, false⟩,[14, 4, 235, 5, 36, 19, 226],⟨areaIndex (7,8,9),true,(79449/500000)⟩⟩, .regular ⟨.polynomial 73,[232, 1],⟨areaIndex (2,4,5),true,(349107/500000)⟩⟩,
   .regular ⟨.polynomial 60,[34, 13, 30],⟨areaIndex (0,3,5),true,(536547/1000000)⟩⟩, .regular ⟨.polynomial 74,[244, 30, 3],⟨areaIndex (2,5,7),true,(89673/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(89673/250000)⟩, ⟨areaIndex (0,3,5),true,(536547/1000000)⟩, ⟨areaIndex (2,4,5),true,(349107/500000)⟩,
   ⟨areaIndex (7,8,9),true,(79449/500000)⟩, ⟨areaIndex (5,7,8),true,(24591/250000)⟩, ⟨areaIndex (4,5,8),true,(40777/200000)⟩,
   ⟨areaIndex (3,7,8),true,(56373/500000)⟩, ⟨areaIndex (5,7,9),false,(317361/1000000)⟩, ⟨areaIndex (4,5,7),true,(5353/31250)⟩,
   ⟨areaIndex (3,4,7),true,(18777/200000)⟩, ⟨areaIndex (4,5,8),false,(358661/1000000)⟩, ⟨areaIndex (2,8,9),true,(34987/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 42,[245, 11, 230],⟨areaIndex (2,5,9),true,(72187/200000)⟩⟩, .regular ⟨.polynomial 43,[10, 240, 9],⟨areaIndex (3,4,5),true,(358181/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 8, 237],⟨areaIndex (3,4,8),true,(299631/1000000)⟩⟩, .regular ⟨.polynomial 64,[11, 37, 36],⟨areaIndex (4,5,9),true,(482707/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[239, 38, 7],⟨areaIndex (4,8,9),true,(355377/1000000)⟩⟩, .regular ⟨.polynomial 3,[44, 4, 255, 7, 24],⟨areaIndex (2,4,9),true,(206261/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 246, 0, 4, 27],⟨areaIndex (2,3,4),true,(106617/500000)⟩⟩, .regular ⟨.polynomial 75,[0, 242, 255, 4, 21],⟨areaIndex (3,4,7),true,(98111/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[10, 243, 256, 13, 22],⟨areaIndex (4,5,7),true,(43143/250000)⟩⟩, .regular ⟨.polynomial 66,[29, 41, 10, 254, 28],⟨areaIndex (0,5,8),true,(168439/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 240, 255, 6, 32],⟨areaIndex (4,5,8),true,(51741/250000)⟩⟩, .regular ⟨.polynomial 76,[11, 241, 256, 44, 33],⟨areaIndex (5,7,8),true,(12413/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(12413/125000)⟩, ⟨areaIndex (4,5,8),true,(51741/250000)⟩, ⟨areaIndex (0,5,8),true,(168439/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(43143/250000)⟩, ⟨areaIndex (3,4,7),true,(98111/1000000)⟩, ⟨areaIndex (2,3,4),true,(106617/500000)⟩,
   ⟨areaIndex (2,4,9),true,(206261/1000000)⟩, ⟨areaIndex (4,8,9),true,(355377/1000000)⟩, ⟨areaIndex (4,5,9),true,(482707/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(299631/1000000)⟩, ⟨areaIndex (3,4,5),true,(358181/1000000)⟩, ⟨areaIndex (2,5,9),true,(72187/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 77,[39, 242, 257, 7, 22],⟨areaIndex (2,8,9),true,(36753/200000)⟩⟩, .regular ⟨.polynomial 78,[263, 9, 12, 253, 195],⟨areaIndex (3,5,9),true,(256401/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[12, 1, 0, 41, 254, 259, 35],⟨areaIndex (2,3,8),true,(253559/1000000)⟩⟩, .regular ⟨.polynomial 19,[17, 27, 14, 7, 9, 254, 36],⟨areaIndex (2,3,7),true,(202317/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[2, 264, 15, 8, 266, 7, 35],⟨areaIndex (4,7,9),true,(22957/200000)⟩⟩, .regular ⟨.polynomial 20,[257, 17, 11, 256, 267, 8, 24],⟨areaIndex (2,3,4),true,(1729/8000)⟩⟩,
   .regular ⟨.polynomial 20,[258, 18, 12, 257, 268, 9, 195],⟨areaIndex (5,7,9),true,(224149/1000000)⟩⟩, .regular ⟨.polynomial 55,[1, 249, 259, 264, 269, 8, 201],⟨areaIndex (3,5,8),true,(3137/20000)⟩⟩,
   .regular ⟨.polynomial 56,[268, 250, 255, 19, 47, 1, 41],⟨areaIndex (2,7,8),true,(186507/1000000)⟩⟩, .regular ⟨.polynomial 80,[261, 0, 15, 27, 271, 256, 198],⟨areaIndex (7,8,9),true,(32189/200000)⟩⟩,
   .regular ⟨.polynomial 69,[7, 267, 2],⟨areaIndex (2,3,5),true,(503409/1000000)⟩⟩, .regular ⟨.polynomial 28,[271, 2, 258],⟨areaIndex (2,4,8),true,(372507/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(372507/1000000)⟩, ⟨areaIndex (2,3,5),true,(503409/1000000)⟩, ⟨areaIndex (7,8,9),true,(32189/200000)⟩,
   ⟨areaIndex (2,7,8),true,(186507/1000000)⟩, ⟨areaIndex (3,5,8),true,(3137/20000)⟩, ⟨areaIndex (5,7,9),true,(224149/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(1729/8000)⟩, ⟨areaIndex (4,7,9),true,(22957/200000)⟩, ⟨areaIndex (2,3,7),true,(202317/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(253559/1000000)⟩, ⟨areaIndex (3,5,9),true,(256401/1000000)⟩, ⟨areaIndex (2,8,9),true,(36753/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 29,[269, 3, 12],⟨areaIndex (2,5,7),true,(378811/1000000)⟩⟩, .regular ⟨.polynomial 30,[270, 12, 255],⟨areaIndex (2,5,9),true,(73953/200000)⟩⟩,
   .regular ⟨.polynomial 31,[18, 265, 17],⟨areaIndex (3,4,5),true,(363683/1000000)⟩⟩, .regular ⟨.polynomial 81,[19, 33, 262],⟨areaIndex (3,4,8),true,(303857/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[19, 11, 9],⟨areaIndex (4,5,9),true,(255753/500000)⟩⟩, .regular ⟨.polynomial 70,[264, 12, 7],⟨areaIndex (4,8,9),true,(36873/100000)⟩⟩,
   .regular ⟨.polynomial 33,[32],⟨areaIndex (2,4,9),false,(150893/500000)⟩⟩, .regular ⟨.polynomial 34,[2],⟨areaIndex (2,5,9),false,(244247/500000)⟩⟩,
   .regular ⟨.polynomial 34,[6],⟨areaIndex (4,5,9),false,(126047/200000)⟩⟩, .regular ⟨.polynomial 36,[6],⟨areaIndex (2,3,5),false,(636317/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[11],⟨areaIndex (3,4,5),false,(496591/1000000)⟩⟩, .regular ⟨.polynomial 37,[17],⟨areaIndex (2,4,5),false,(6271/8000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(6271/8000)⟩, ⟨areaIndex (3,4,5),false,(496591/1000000)⟩, ⟨areaIndex (2,3,5),false,(636317/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(126047/200000)⟩, ⟨areaIndex (2,5,9),false,(244247/500000)⟩, ⟨areaIndex (2,4,9),false,(150893/500000)⟩,
   ⟨areaIndex (4,8,9),true,(36873/100000)⟩, ⟨areaIndex (4,5,9),true,(255753/500000)⟩, ⟨areaIndex (3,4,8),true,(303857/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(363683/1000000)⟩, ⟨areaIndex (2,5,9),true,(73953/200000)⟩, ⟨areaIndex (2,5,7),true,(378811/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 37,[38],⟨areaIndex (2,3,4),false,(150893/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[262, 26, 27, 306, 312, 19, 14],⟨areaIndex (2,3,8),true,(13237/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[4, 18, 283, 0, 20, 2],⟨areaIndex (2,4,8),false,(444499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[5, 19, 284, 1, 41, 12],⟨areaIndex (4,5,8),true,(11263/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[6, 20, 285, 2, 9, 280, 7],⟨areaIndex (4,8,9),false,(443571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[5, 32, 16, 289, 291, 281, 27],⟨areaIndex (3,7,9),true,(56193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, false⟩,[6, 2, 287, 18, 24, 19],⟨areaIndex (2,3,8),true,(264867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, false⟩,[7, 3, 288, 19, 37, 17],⟨areaIndex (2,8,9),true,(200187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[8, 4, 289, 20, 294, 284, 30],⟨areaIndex (3,8,9),true,(3413/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, false⟩,[6, 280, 24, 293, 27, 17],⟨areaIndex (3,4,7),true,(13599/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, false⟩,[7, 281, 25, 294, 48, 6],⟨areaIndex (4,5,7),true,(193213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,9, true⟩,[8, 282, 26, 295, 41, 17],⟨areaIndex (4,7,9),true,(60151/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(60151/500000)⟩, ⟨areaIndex (4,5,7),true,(193213/1000000)⟩, ⟨areaIndex (3,4,7),true,(13599/125000)⟩,
   ⟨areaIndex (3,8,9),true,(3413/20000)⟩, ⟨areaIndex (2,8,9),true,(200187/1000000)⟩, ⟨areaIndex (2,3,8),true,(264867/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(56193/500000)⟩, ⟨areaIndex (4,8,9),false,(443571/1000000)⟩, ⟨areaIndex (4,5,8),true,(11263/50000)⟩,
   ⟨areaIndex (2,4,8),false,(444499/1000000)⟩, ⟨areaIndex (2,3,8),true,(13237/50000)⟩, ⟨areaIndex (2,3,4),false,(150893/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,5,9, true⟩,[9, 283, 27, 296, 22, 15, 278],⟨areaIndex (5,7,9),false,(269693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[17, 279, 5, 294, 15, 299],⟨areaIndex (2,3,8),false,(376327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,7, false⟩,[18, 280, 6, 295, 34, 289, 8],⟨areaIndex (3,7,8),true,(58751/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[19, 281, 7, 296, 53, 22],⟨areaIndex (4,5,8),true,(230307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,5,7, true⟩,[20, 282, 8, 297, 27, 33],⟨areaIndex (5,7,8),true,(14349/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,8,9, false⟩,[18, 6, 292, 7, 8, 23, 283],⟨areaIndex (7,8,9),true,(174849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,3, true⟩,[13, 0, 6, 289, 17, 4, 304],⟨areaIndex (2,3,7),false,(49709/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,8, true⟩,[14, 1, 7, 290, 31, 11],⟨areaIndex (2,7,8),true,(23601/125000)⟩⟩,
   .regular ⟨.polynomial 73,[291, 3],⟨areaIndex (2,4,5),true,(357321/500000)⟩⟩, .regular ⟨.polynomial 63,[14, 302, 37],⟨areaIndex (2,3,5),true,(514717/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[306, 2, 293],⟨areaIndex (2,4,8),true,(46851/125000)⟩⟩, .regular ⟨.polynomial 74,[304, 3, 6],⟨areaIndex (2,5,7),true,(1983/5000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(1983/5000)⟩, ⟨areaIndex (2,4,8),true,(46851/125000)⟩, ⟨areaIndex (2,3,5),true,(514717/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(357321/500000)⟩, ⟨areaIndex (2,7,8),true,(23601/125000)⟩, ⟨areaIndex (2,3,7),false,(49709/200000)⟩,
   ⟨areaIndex (7,8,9),true,(174849/1000000)⟩, ⟨areaIndex (5,7,8),true,(14349/125000)⟩, ⟨areaIndex (4,5,8),true,(230307/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(58751/500000)⟩, ⟨areaIndex (2,3,8),false,(376327/1000000)⟩, ⟨areaIndex (5,7,9),false,(269693/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 42,[305, 16, 290],⟨areaIndex (2,5,9),true,(386187/1000000)⟩⟩, .regular ⟨.polynomial 43,[15, 300, 14],⟨areaIndex (3,4,5),true,(79001/200000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 11, 297],⟨areaIndex (3,4,8),true,(159647/500000)⟩⟩, .regular ⟨.polynomial 83,[45, 308, 5, 4, 27],⟨areaIndex (2,3,8),true,(33969/125000)⟩⟩,
   .regular ⟨.polynomial 84,[48, 3, 314, 4, 30],⟨areaIndex (2,7,9),true,(11297/62500)⟩⟩, .regular ⟨.polynomial 6,[7, 305, 315, 3, 28],⟨areaIndex (3,5,9),true,(35043/125000)⟩⟩,
   .regular ⟨.polynomial 65,[2, 306, 316, 3, 29],⟨areaIndex (3,8,9),true,(182139/1000000)⟩⟩, .regular ⟨.polynomial 47,[10, 302, 315, 15, 28],⟨areaIndex (4,5,7),true,(98853/500000)⟩⟩,
   .regular ⟨.polynomial 48,[11, 2, 7, 6, 35],⟨areaIndex (2,3,5),true,(8749/15625)⟩⟩, .regular ⟨.polynomial 48,[12, 3, 8, 7, 35],⟨areaIndex (4,5,9),true,(69323/125000)⟩⟩,
   .regular ⟨.polynomial 85,[10, 4, 9, 309, 36],⟨areaIndex (5,7,9),true,(231173/1000000)⟩⟩, .regular ⟨.polynomial 85,[37, 22, 10, 310, 11],⟨areaIndex (3,5,9),false,(171073/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(171073/500000)⟩, ⟨areaIndex (5,7,9),true,(231173/1000000)⟩, ⟨areaIndex (4,5,9),true,(69323/125000)⟩,
   ⟨areaIndex (2,3,5),true,(8749/15625)⟩, ⟨areaIndex (4,5,7),true,(98853/500000)⟩, ⟨areaIndex (3,8,9),true,(182139/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(35043/125000)⟩, ⟨areaIndex (2,7,9),true,(11297/62500)⟩, ⟨areaIndex (2,3,8),true,(33969/125000)⟩,
   ⟨areaIndex (3,4,8),true,(159647/500000)⟩, ⟨areaIndex (3,4,5),true,(79001/200000)⟩, ⟨areaIndex (2,5,9),true,(386187/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 49,[15, 302, 317, 2, 40],⟨areaIndex (4,5,8),true,(60409/250000)⟩⟩, .regular ⟨.polynomial 76,[13, 303, 318, 2, 41],⟨areaIndex (5,7,8),true,(29879/250000)⟩⟩,
   .regular ⟨.polynomial 86,[313, 4, 8, 6, 25],⟨areaIndex (3,4,5),true,(198377/500000)⟩⟩, .regular ⟨.polynomial 87,[0, 305, 9, 2, 42],⟨areaIndex (3,5,8),true,(10377/62500)⟩⟩,
   .regular ⟨.polynomial 88,[16, 34, 11, 315, 21],⟨areaIndex (5,7,9),true,(123483/500000)⟩⟩, .regular ⟨.polynomial 88,[22, 28, 12, 316, 35],⟨areaIndex (2,5,7),false,(446861/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[326, 1, 13, 10, 0],⟨areaIndex (4,7,9),true,(16421/125000)⟩⟩, .regular ⟨.polynomial 90,[318, 0, 37, 11, 30],⟨areaIndex (3,4,7),true,(15961/125000)⟩⟩,
   .regular ⟨.polynomial 91,[21, 4, 325, 17, 30],⟨areaIndex (4,5,8),true,(244267/1000000)⟩⟩, .regular ⟨.polynomial 92,[18, 311, 14, 0, 40],⟨areaIndex (3,5,8),true,(41811/250000)⟩⟩,
   .regular ⟨.polynomial 78,[332, 12, 21, 322, 10],⟨areaIndex (2,4,9),true,(127857/500000)⟩⟩, .regular ⟨.polynomial 78,[333, 13, 22, 323, 52],⟨areaIndex (3,5,9),true,(289913/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(289913/1000000)⟩, ⟨areaIndex (2,4,9),true,(127857/500000)⟩, ⟨areaIndex (3,5,8),true,(41811/250000)⟩,
   ⟨areaIndex (4,5,8),true,(244267/1000000)⟩, ⟨areaIndex (3,4,7),true,(15961/125000)⟩, ⟨areaIndex (4,7,9),true,(16421/125000)⟩,
   ⟨areaIndex (2,5,7),false,(446861/1000000)⟩, ⟨areaIndex (5,7,9),true,(123483/500000)⟩, ⟨areaIndex (3,5,8),true,(10377/62500)⟩,
   ⟨areaIndex (3,4,5),true,(198377/500000)⟩, ⟨areaIndex (5,7,8),true,(29879/250000)⟩, ⟨areaIndex (4,5,8),true,(60409/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 93,[334, 7, 23, 42, 12],⟨areaIndex (2,7,9),true,(193981/1000000)⟩⟩, .regular ⟨.polynomial 94,[52, 30, 1, 333, 325, 25, 0],⟨areaIndex (3,4,5),false,(239189/500000)⟩⟩,
   .regular ⟨.polynomial 18,[334, 4, 321, 17, 27, 325, 0],⟨areaIndex (2,7,8),true,(107117/500000)⟩⟩, .regular ⟨.polynomial 19,[54, 32, 26, 7, 4, 326, 45],⟨areaIndex (2,4,5),false,(743411/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[55, 33, 27, 8, 5, 327, 31],⟨areaIndex (3,7,9),false,(116911/1000000)⟩⟩, .regular ⟨.polynomial 95,[1, 0, 29, 329, 337, 5, 339],⟨areaIndex (4,5,7),false,(49607/200000)⟩⟩,
   .regular ⟨.polynomial 96,[9, 340, 335, 330, 31, 6, 2],⟨areaIndex (3,8,9),true,(94179/500000)⟩⟩, .regular ⟨.polynomial 97,[339, 0, 326, 341, 4, 331, 2],⟨areaIndex (2,4,8),true,(394231/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[23, 327, 10, 340, 337, 12, 42],⟨areaIndex (4,5,7),true,(211259/1000000)⟩⟩, .regular ⟨.polynomial 68,[9, 341, 32, 13, 343, 0, 59],⟨areaIndex (4,7,9),true,(150743/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[339, 0, 324, 342, 33, 329, 4],⟨areaIndex (2,8,9),true,(23619/100000)⟩⟩, .regular ⟨.polynomial 100,[18, 3, 10, 14, 34, 330, 54],⟨areaIndex (2,5,7),true,(81457/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(81457/200000)⟩, ⟨areaIndex (2,8,9),true,(23619/100000)⟩, ⟨areaIndex (4,7,9),true,(150743/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(211259/1000000)⟩, ⟨areaIndex (2,4,8),true,(394231/1000000)⟩, ⟨areaIndex (3,8,9),true,(94179/500000)⟩,
   ⟨areaIndex (4,5,7),false,(49607/200000)⟩, ⟨areaIndex (3,7,9),false,(116911/1000000)⟩, ⟨areaIndex (2,4,5),false,(743411/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(107117/500000)⟩, ⟨areaIndex (3,4,5),false,(239189/500000)⟩, ⟨areaIndex (2,7,9),true,(193981/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 20,[336, 0, 13, 335, 346, 3, 59],⟨areaIndex (5,7,9),true,(33677/125000)⟩⟩, .regular ⟨.polynomial 20,[60, 48, 14, 336, 347, 4, 337],⟨areaIndex (2,5,7),false,(51023/125000)⟩⟩,
   .regular ⟨.polynomial 101,[57, 0, 3, 5, 15, 24, 1],⟨areaIndex (2,4,8),false,(373399/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(373399/1000000)⟩, ⟨areaIndex (2,5,7),false,(51023/125000)⟩, ⟨areaIndex (5,7,9),true,(33677/125000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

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
  exact false_of_endpoints (l := 7) (u := 0)
    (index := areaIndex (2,4,8)) (low := (394231/1000000))
    (high := (373399/1000000)) hb27
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmppmmpStage0
