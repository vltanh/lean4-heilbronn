module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmppmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmppmmmStage0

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
   Bracket.fact (5,8,9) false, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) false, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(104366233627/125000000000)⟩, ⟨areaIndex (3,4,5),false,(28749898247/50000000000)⟩, ⟨areaIndex (2,4,5),false,(219713/250000)⟩,
   ⟨areaIndex (1,5,9),false,(193592945117/200000000000)⟩, ⟨areaIndex (1,4,9),false,(211666359577/250000000000)⟩, ⟨areaIndex (1,4,5),false,(219713/250000)⟩,
   ⟨areaIndex (1,3,5),false,(197615443187/200000000000)⟩, ⟨areaIndex (1,3,4),false,(72947053261/100000000000)⟩, ⟨areaIndex (1,2,5),false,(773147/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(773147/1000000)⟩, ⟨areaIndex (0,5,9),false,(4399/5000)⟩, ⟨areaIndex (0,4,9),false,(439899498049/500000000000)⟩,
   ⟨areaIndex (0,4,5),false,(966517487/1250000000)⟩, ⟨areaIndex (0,3,5),false,(4399/5000)⟩, ⟨areaIndex (0,3,4),false,(146268092497/200000000000)⟩,
   ⟨areaIndex (0,2,5),false,(966517487/1250000000)⟩, ⟨areaIndex (0,2,4),false,(219713/250000)⟩, ⟨areaIndex (0,1,9),false,(662518555023/1000000000000)⟩,
   ⟨areaIndex (0,1,5),false,(2149171041/5000000000)⟩, ⟨areaIndex (0,1,4),false,(18357577113/25000000000)⟩, ⟨areaIndex (0,1,2),false,(12170106927/25000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(21250101753/50000000000)⟩,
   ⟨areaIndex (2,3,4),true,(30287/250000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(937773243/3125000000)⟩, ⟨areaIndex (1,3,5),true,(90823188279/200000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(501951/1000000)⟩, ⟨areaIndex (0,2,3),true,(53731907503/200000000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(383334423/2500000000)⟩, ⟨areaIndex (0,1,3),true,(6058553573/40000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (193592945117/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (211666359577/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (773147/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (4399/5000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (439899498049/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (146268092497/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (662518555023/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (2149171041/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (12170106927/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (937773243/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (90823188279/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (383334423/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (6058553573/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (4,5,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 4 3 5 8 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 4 0 3 5 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 3 5 1 2 4 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 3 5 2 4 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 3 5 4 7 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 4 8 0 1 3 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,4,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,4,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,2,4,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,4,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,4,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (2,5,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (3,4,5,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,5,8,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (4,7,8,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (5,7,8,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def terms24 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((439899/500000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((439899/500000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-1023/1000),[(1,3,5)]), ((-1023/1000),[(1,5,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms30 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,4,5) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,4,5) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,5,7) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (2,5,7) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (3,4,5) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (3,5,9) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨4,2,5,7,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨4,5,7,8,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨5,1,2,4,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨9,0,2,4,5⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 0 2 1 4 5 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 2 4 1 5 7 9

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 2 7 3 4 5 9

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 3 7 0 2 4 8

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 3 7 2 4 5 9

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 5 9 0 3 4 8

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 5 9 2 3 4 8

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (1,4,7,9)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (1,5,7,8)

def clause63 : Clause := [(relation63.index facts false).getD []]

def terms64 : SignedPoly := [((-1),[(1,4,9),(4,8,9)]), ((1023/1000),[(1,4,9)]), ((-1023/1000),[(1,8,9)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 1) (c := 0) (d := 8) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation65 : Relation := .fan (0,2,4) 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (0,3,5) 8

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .fan (1,4,9) 7

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .fan (4,8,9) 7

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 2 4 1 3 5 7

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .affine (1,3,4,7)

def clause72 : Clause := [(relation72.index facts true).getD []]

def terms73 : SignedPoly := [((1),[(1,2,4),(2,4,8)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,8)])]

def clause73 : Clause := [(terms73.index facts).getD []]

theorem clause73_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause73).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms73 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 8) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms73,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation74 : Relation := .six 2 4 1 3 7 8

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (0,3,5,8)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .fan (1,3,5) 8

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .fan (2,3,5) 8

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .affine (1,3,5,8)

def clause79 : Clause := [(relation79.index facts true).getD []]

def terms80 : SignedPoly := [((1),[(1,3,4),(3,4,8)]), ((-1023/1000),[(1,3,4)]), ((1023/1000),[(1,3,8)])]

def clause80 : Clause := [(terms80.index facts).getD []]

theorem clause80_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause80).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms80 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 1) (c := 0) (d := 8) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms80,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation81 : Relation := .plucker ⟨2,0,3,5,9⟩

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨9,0,2,3,5⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .six 7 9 0 2 4 5

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (0,4,7,9)

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .fan (0,4,9) 7

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .six 3 7 0 4 5 9

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .six 4 7 2 3 5 9

def clause88 : Clause := [(relation88.index facts true).getD []]

def terms89 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause89 : Clause := [(terms89.index facts).getD []]

theorem clause89_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause89).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms89 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms89,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation90 : Relation := .fan (2,4,8) 7

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .fan (3,4,8) 7

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .plucker ⟨4,0,5,7,9⟩

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨9,0,3,4,5⟩

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .plucker ⟨9,1,3,4,5⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .six 4 7 3 5 8 9

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .six 4 9 0 2 3 5

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .six 4 9 1 2 3 5

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .six 5 9 1 3 4 8

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .six 8 9 0 2 4 5

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .affine (0,5,7,8)

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .affine (2,3,5,8)

def clause101 : Clause := [(relation101.index facts true).getD []]

def terms102 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause102 : Clause := [(terms102.index facts).getD []]

theorem clause102_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause102).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms102 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms102,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   clause24_holds S hbox hs,
   clause25_holds S hbox hs,
   clause26_holds S hbox hs,
   clause27_holds S hbox hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   clause64_holds S hs,
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   clause73_holds S hs,
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   clause80_holds S hs,
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   clause89_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   clause102_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 45, 38],⟨areaIndex (1,2,7),false,(587147/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 28, 25],⟨areaIndex (5,7,9),false,(64893/100000)⟩⟩,
   .regular ⟨.polynomial 2,[67, 56, 64, 60, 21],⟨areaIndex (0,2,5),true,(98907/1000000)⟩⟩, .regular ⟨.polynomial 3,[68, 42, 0, 52, 19],⟨areaIndex (1,2,5),true,(104837/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 40, 52, 43, 13],⟨areaIndex (2,5,9),true,(9609/100000)⟩⟩, .regular ⟨.polynomial 5,[63, 31, 59, 41, 7],⟨areaIndex (0,4,9),true,(425897/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[52, 44, 51, 45, 15],⟨areaIndex (4,5,7),true,(14947/125000)⟩⟩, .regular ⟨.polynomial 7,[0, 28, 33, 29, 5],⟨areaIndex (4,5,8),true,(23319/200000)⟩⟩,
   .regular ⟨.polynomial 8,[38, 2, 29, 64, 37, 60, 20],⟨areaIndex (3,8,9),true,(5917/50000)⟩⟩, .regular ⟨.polynomial 9,[64, 47, 40, 67, 60, 51, 11],⟨areaIndex (0,3,7),true,(121099/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[59, 41, 48, 57, 55, 51, 11],⟨areaIndex (1,2,7),true,(187313/1000000)⟩⟩, .regular ⟨.polynomial 11,[49, 41, 36, 52, 48, 42, 12],⟨areaIndex (2,7,8),true,(64453/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(64453/500000)⟩, ⟨areaIndex (1,2,7),true,(187313/1000000)⟩, ⟨areaIndex (0,3,7),true,(121099/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(5917/50000)⟩, ⟨areaIndex (4,5,8),true,(23319/200000)⟩, ⟨areaIndex (4,5,7),true,(14947/125000)⟩,
   ⟨areaIndex (0,4,9),true,(425897/1000000)⟩, ⟨areaIndex (2,5,9),true,(9609/100000)⟩, ⟨areaIndex (1,2,5),true,(104837/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(98907/1000000)⟩, ⟨areaIndex (5,7,9),false,(64893/100000)⟩, ⟨areaIndex (1,2,7),false,(587147/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[37, 41, 35, 43, 36, 42, 13],⟨areaIndex (7,8,9),true,(26323/250000)⟩⟩, .regular ⟨.polynomial 13,[77, 5, 60, 65, 75, 46, 26],⟨areaIndex (1,4,8),true,(97567/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 67, 48],⟨areaIndex (0,3,4),true,(307099/1000000)⟩⟩, .regular ⟨.polynomial 15,[67, 65, 7],⟨areaIndex (0,4,5),true,(60519/200000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 61, 54],⟨areaIndex (1,2,4),true,(373313/1000000)⟩⟩, .regular ⟨.polynomial 17,[3, 60, 9],⟨areaIndex (1,4,5),true,(153581/500000)⟩⟩,
   .regular ⟨.polynomial 18,[56, 6, 43],⟨areaIndex (2,4,8),true,(157453/500000)⟩⟩, .regular ⟨.polynomial 19,[54, 7, 41],⟨areaIndex (2,5,7),true,(157453/500000)⟩⟩,
   .regular ⟨.polynomial 20,[54, 51, 13],⟨areaIndex (3,4,5),true,(38197/125000)⟩⟩, .regular ⟨.polynomial 21,[51, 12, 42],⟨areaIndex (3,5,9),true,(15217/50000)⟩⟩,
   .regular ⟨.polynomial 22,[47, 46, 9],⟨areaIndex (4,8,9),true,(72823/250000)⟩⟩, .regular ⟨.polynomial 23,[45, 44, 10],⟨areaIndex (5,7,9),true,(72823/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(72823/250000)⟩, ⟨areaIndex (4,8,9),true,(72823/250000)⟩, ⟨areaIndex (3,5,9),true,(15217/50000)⟩,
   ⟨areaIndex (3,4,5),true,(38197/125000)⟩, ⟨areaIndex (2,5,7),true,(157453/500000)⟩, ⟨areaIndex (2,4,8),true,(157453/500000)⟩,
   ⟨areaIndex (1,4,5),true,(153581/500000)⟩, ⟨areaIndex (1,2,4),true,(373313/1000000)⟩, ⟨areaIndex (0,4,5),true,(60519/200000)⟩,
   ⟨areaIndex (0,3,4),true,(307099/1000000)⟩, ⟨areaIndex (1,4,8),true,(97567/1000000)⟩, ⟨areaIndex (7,8,9),true,(26323/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[63],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 25,[51],⟨areaIndex (2,5,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 26,[52],⟨areaIndex (3,4,9),false,(92899/500000)⟩⟩, .regular ⟨.polynomial 26,[59],⟨areaIndex (4,5,9),false,(393399/500000)⟩⟩,
   .regular ⟨.polynomial 27,[7],⟨areaIndex (3,5,9),false,(287111/500000)⟩⟩, .support 28 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [12, 36] ⟨areaIndex (1,2,3),true,(53557/500000)⟩,
   .support 29 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [77, 1] ⟨areaIndex (1,5,9),true,(39843/200000)⟩, .regular ⟨.polynomial 30,[1],⟨areaIndex (1,2,5),true,(53557/500000)⟩⟩,
   .regular ⟨.polynomial 31,[16],⟨areaIndex (0,2,5),true,(60519/200000)⟩⟩, .regular ⟨.polynomial 32,[12],⟨areaIndex (2,3,5),false,(86803/125000)⟩⟩,
   .regular ⟨.polynomial 33,[73],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[47, 27, 85, 87, 96, 80, 79],⟨areaIndex (1,7,8),true,(115371/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(115371/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(86803/125000)⟩,
   ⟨areaIndex (0,2,5),true,(60519/200000)⟩, ⟨areaIndex (1,2,5),true,(53557/500000)⟩, ⟨areaIndex (1,5,9),true,(39843/200000)⟩,
   ⟨areaIndex (1,2,3),true,(53557/500000)⟩, ⟨areaIndex (3,5,9),false,(287111/500000)⟩, ⟨areaIndex (4,5,9),false,(393399/500000)⟩,
   ⟨areaIndex (3,4,9),false,(92899/500000)⟩, ⟨areaIndex (2,5,9),false,(153/500)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[48, 28, 86, 88, 95, 78, 77],⟨areaIndex (2,3,8),true,(89969/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,2, true⟩,[46, 75, 82, 26, 102, 53],⟨areaIndex (0,2,7),false,(164059/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,9, true⟩,[47, 76, 83, 27, 98, 95, 49],⟨areaIndex (0,7,9),false,(80721/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,1,9, true⟩,[48, 77, 84, 28, 87, 43],⟨areaIndex (1,7,9),false,(39487/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,4,5, false⟩,[49, 78, 85, 29, 22, 79],⟨areaIndex (4,5,7),true,(120427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[7, 71, 76, 4, 106, 105, 103],⟨areaIndex (0,1,8),true,(100829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[8, 72, 77, 5, 84, 44],⟨areaIndex (2,4,8),false,(627229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[9, 73, 78, 6, 8, 44],⟨areaIndex (3,4,8),false,(461967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[10, 74, 79, 7, 83, 23],⟨areaIndex (4,5,8),true,(133867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[47, 4, 25, 83, 85, 77, 23],⟨areaIndex (3,7,9),true,(115363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[48, 1, 81, 27, 86, 78, 24],⟨areaIndex (3,8,9),true,(84363/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, false⟩,[4, 72, 35, 85, 86, 2],⟨areaIndex (4,5,7),true,(30687/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(30687/250000)⟩, ⟨areaIndex (3,8,9),true,(84363/500000)⟩, ⟨areaIndex (3,7,9),true,(115363/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(133867/1000000)⟩, ⟨areaIndex (3,4,8),false,(461967/1000000)⟩, ⟨areaIndex (2,4,8),false,(627229/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(100829/1000000)⟩, ⟨areaIndex (4,5,7),true,(120427/1000000)⟩, ⟨areaIndex (1,7,9),false,(39487/62500)⟩,
   ⟨areaIndex (0,7,9),false,(80721/125000)⟩, ⟨areaIndex (0,2,7),false,(164059/250000)⟩, ⟨areaIndex (2,3,8),true,(89969/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,2,9, false⟩,[49, 0, 79, 82, 88, 84, 43],⟨areaIndex (2,7,9),true,(93499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[5, 74, 77, 83, 113, 112, 7],⟨areaIndex (0,1,7),true,(15199/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[21, 71, 3, 80, 114, 112, 110],⟨areaIndex (0,1,8),true,(25617/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[22, 72, 4, 81, 98, 20],⟨areaIndex (1,5,8),true,(26453/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[23, 73, 5, 82, 94, 54, 88],⟨areaIndex (2,4,8),false,(111899/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[24, 74, 6, 83, 32, 79],⟨areaIndex (4,5,8),true,(161889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[25, 75, 7, 84, 86, 26],⟨areaIndex (4,8,9),false,(6461/12500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[27, 31, 79, 7, 38, 23, 103],⟨areaIndex (1,2,7),true,(198447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[28, 77, 33, 2, 114, 23, 113],⟨areaIndex (0,2,8),true,(43787/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[29, 78, 34, 3, 96, 52],⟨areaIndex (2,5,8),true,(50901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,4,5, false⟩,[3, 45, 82, 83, 4, 84],⟨areaIndex (4,5,7),true,(38499/250000)⟩⟩, .regular ⟨.polynomial 34,[111, 109, 5],⟨areaIndex (0,4,5),true,(347889/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(347889/1000000)⟩, ⟨areaIndex (4,5,7),true,(38499/250000)⟩, ⟨areaIndex (2,5,8),true,(50901/500000)⟩,
   ⟨areaIndex (0,2,8),true,(43787/200000)⟩, ⟨areaIndex (1,2,7),true,(198447/1000000)⟩, ⟨areaIndex (4,8,9),false,(6461/12500)⟩,
   ⟨areaIndex (4,5,8),true,(161889/1000000)⟩, ⟨areaIndex (2,4,8),false,(111899/200000)⟩, ⟨areaIndex (1,5,8),true,(26453/250000)⟩,
   ⟨areaIndex (0,1,8),true,(25617/250000)⟩, ⟨areaIndex (0,1,7),true,(15199/125000)⟩, ⟨areaIndex (2,7,9),true,(93499/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 0,[4, 105, 98],⟨areaIndex (1,2,4),true,(384447/1000000)⟩⟩, .regular ⟨.polynomial 35,[47, 9, 7],⟨areaIndex (1,4,5),true,(91317/250000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 26, 84],⟨areaIndex (1,5,7),true,(314183/1000000)⟩⟩, .regular ⟨.polynomial 37,[5, 51, 85],⟨areaIndex (2,5,7),true,(80927/250000)⟩⟩,
   .regular ⟨.polynomial 38,[98, 95, 5],⟨areaIndex (3,4,5),true,(84999/250000)⟩⟩, .regular ⟨.polynomial 39,[95, 18, 86],⟨areaIndex (3,5,9),true,(177363/500000)⟩⟩,
   .regular ⟨.polynomial 3,[131, 105, 33, 5, 82],⟨areaIndex (1,2,5),true,(102903/500000)⟩⟩, .regular ⟨.polynomial 40,[0, 107, 115, 108, 41],⟨areaIndex (1,2,3),true,(47929/250000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 104, 116, 107, 77],⟨areaIndex (2,5,9),true,(21647/200000)⟩⟩, .regular ⟨.polynomial 41,[111, 0, 109, 108, 35],⟨areaIndex (2,4,9),true,(4473/40000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 96, 8, 0, 72],⟨areaIndex (1,4,9),true,(350061/1000000)⟩⟩, .regular ⟨.polynomial 43,[110, 103, 1, 6, 43],⟨areaIndex (2,3,4),true,(130353/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(130353/1000000)⟩, ⟨areaIndex (1,4,9),true,(350061/1000000)⟩, ⟨areaIndex (2,4,9),true,(4473/40000)⟩,
   ⟨areaIndex (2,5,9),true,(21647/200000)⟩, ⟨areaIndex (1,2,3),true,(47929/250000)⟩, ⟨areaIndex (1,2,5),true,(102903/500000)⟩,
   ⟨areaIndex (3,5,9),true,(177363/500000)⟩, ⟨areaIndex (3,4,5),true,(84999/250000)⟩, ⟨areaIndex (2,5,7),true,(80927/250000)⟩,
   ⟨areaIndex (1,5,7),true,(314183/1000000)⟩, ⟨areaIndex (1,4,5),true,(91317/250000)⟩, ⟨areaIndex (1,2,4),true,(384447/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[110, 98, 2, 13, 74],⟨areaIndex (4,7,9),true,(93033/1000000)⟩⟩, .regular ⟨.polynomial 45,[19, 0, 99, 98, 18],⟨areaIndex (4,5,7),true,(77003/500000)⟩⟩,
   .regular ⟨.polynomial 46,[41, 100, 14, 5, 76],⟨areaIndex (0,5,9),true,(281793/1000000)⟩⟩, .regular ⟨.polynomial 47,[15, 96, 0, 21, 47],⟨areaIndex (0,5,8),true,(99101/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 102, 14, 7, 78],⟨areaIndex (1,5,9),true,(103751/500000)⟩⟩, .regular ⟨.polynomial 49,[124, 98, 0, 107, 48],⟨areaIndex (1,5,8),true,(53577/500000)⟩⟩,
   .regular ⟨.polynomial 50,[117, 99, 9, 24, 50],⟨areaIndex (2,5,8),true,(104301/1000000)⟩⟩, .regular ⟨.polynomial 51,[14, 100, 109, 105, 50],⟨areaIndex (4,5,8),true,(20933/125000)⟩⟩,
   .regular ⟨.polynomial 52,[137, 106, 5, 10, 91],⟨areaIndex (2,5,9),true,(13647/125000)⟩⟩, .regular ⟨.polynomial 53,[129, 15, 4, 121, 55],⟨areaIndex (1,3,9),true,(170873/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[122, 108, 1, 114, 53],⟨areaIndex (2,4,9),true,(813/6250)⟩⟩, .regular ⟨.polynomial 55,[21, 140, 109, 148, 12, 50, 99],⟨areaIndex (1,5,9),true,(11631/50000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(11631/50000)⟩, ⟨areaIndex (2,4,9),true,(813/6250)⟩, ⟨areaIndex (1,3,9),true,(170873/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(13647/125000)⟩, ⟨areaIndex (4,5,8),true,(20933/125000)⟩, ⟨areaIndex (2,5,8),true,(104301/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(53577/500000)⟩, ⟨areaIndex (1,5,9),true,(103751/500000)⟩, ⟨areaIndex (0,5,8),true,(99101/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(281793/1000000)⟩, ⟨areaIndex (4,5,7),true,(77003/500000)⟩, ⟨areaIndex (4,7,9),true,(93033/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 56,[21, 1, 60, 23, 0, 122, 86],⟨areaIndex (1,7,9),true,(198541/1000000)⟩⟩, .regular ⟨.polynomial 57,[20, 36, 19, 123, 117, 21, 57],⟨areaIndex (2,3,7),true,(60297/500000)⟩⟩,
   .regular ⟨.polynomial 10,[25, 117, 124, 133, 131, 127, 87],⟨areaIndex (1,2,7),true,(12773/62500)⟩⟩, .regular ⟨.polynomial 11,[125, 117, 112, 128, 68, 118, 88],⟨areaIndex (2,7,8),true,(67357/500000)⟩⟩,
   .regular ⟨.polynomial 12,[113, 22, 65, 119, 15, 118, 89],⟨areaIndex (7,8,9),true,(119533/1000000)⟩⟩, .regular ⟨.polynomial 58,[147, 117, 141, 3, 32, 123, 36],⟨areaIndex (0,3,7),true,(139871/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[129, 44, 9, 124, 7, 121, 62],⟨areaIndex (2,3,7),true,(32509/250000)⟩⟩, .regular ⟨.polynomial 13,[155, 11, 138, 143, 153, 124, 104],⟨areaIndex (1,4,8),true,(26581/250000)⟩⟩,
   .regular ⟨.polynomial 60,[77, 113, 125, 17, 144, 26, 64],⟨areaIndex (0,3,8),true,(22269/125000)⟩⟩, .regular ⟨.polynomial 61,[21, 114, 126, 12, 74, 27, 65],⟨areaIndex (2,3,8),true,(3064/15625)⟩⟩,
   .regular ⟨.polynomial 14,[4, 147, 128],⟨areaIndex (0,3,4),true,(325871/1000000)⟩⟩, .regular ⟨.polynomial 15,[147, 19, 15],⟨areaIndex (0,4,5),true,(71913/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(71913/200000)⟩, ⟨areaIndex (0,3,4),true,(325871/1000000)⟩, ⟨areaIndex (2,3,8),true,(3064/15625)⟩,
   ⟨areaIndex (0,3,8),true,(22269/125000)⟩, ⟨areaIndex (1,4,8),true,(26581/250000)⟩, ⟨areaIndex (2,3,7),true,(32509/250000)⟩,
   ⟨areaIndex (0,3,7),true,(139871/1000000)⟩, ⟨areaIndex (7,8,9),true,(119533/1000000)⟩, ⟨areaIndex (2,7,8),true,(67357/500000)⟩,
   ⟨areaIndex (1,2,7),true,(12773/62500)⟩, ⟨areaIndex (2,3,7),true,(60297/500000)⟩, ⟨areaIndex (1,7,9),true,(198541/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 16,[9, 141, 134],⟨areaIndex (1,2,4),true,(12199/31250)⟩⟩, .regular ⟨.polynomial 62,[142, 12, 24],⟨areaIndex (1,4,9),true,(192287/500000)⟩⟩,
   .regular ⟨.polynomial 63,[20, 62, 120],⟨areaIndex (1,5,7),true,(12621/40000)⟩⟩, .regular ⟨.polynomial 18,[137, 11, 124],⟨areaIndex (2,4,8),true,(160357/500000)⟩⟩,
   .regular ⟨.polynomial 19,[21, 12, 122],⟨areaIndex (2,5,7),true,(66403/200000)⟩⟩, .regular ⟨.polynomial 20,[135, 132, 27],⟨areaIndex (3,4,5),true,(170003/500000)⟩⟩,
   .regular ⟨.polynomial 22,[127, 29, 13],⟨areaIndex (4,8,9),true,(152783/500000)⟩⟩, .regular ⟨.polynomial 23,[125, 124, 14],⟨areaIndex (5,7,9),true,(305533/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[2],⟨areaIndex (3,5,9),false,(33737/62500)⟩⟩, .regular ⟨.polynomial 27,[39],⟨areaIndex (3,4,5),false,(32817/62500)⟩⟩,
   .support 64 ⟨areaIndex (1,4,9), areaIndex (4,8,9), areaIndex (1,8,9), (1023/1000)⟩ [8, 51] ⟨areaIndex (1,8,9),true,(23783/125000)⟩, .regular ⟨.polynomial 31,[11],⟨areaIndex (0,2,5),true,(71913/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(71913/200000)⟩, ⟨areaIndex (1,8,9),true,(23783/125000)⟩, ⟨areaIndex (3,4,5),false,(32817/62500)⟩,
   ⟨areaIndex (3,5,9),false,(33737/62500)⟩, ⟨areaIndex (5,7,9),true,(305533/1000000)⟩, ⟨areaIndex (4,8,9),true,(152783/500000)⟩,
   ⟨areaIndex (3,4,5),true,(170003/500000)⟩, ⟨areaIndex (2,5,7),true,(66403/200000)⟩, ⟨areaIndex (2,4,8),true,(160357/500000)⟩,
   ⟨areaIndex (1,5,7),true,(12621/40000)⟩, ⟨areaIndex (1,4,9),true,(192287/500000)⟩, ⟨areaIndex (1,2,4),true,(12199/31250)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 32,[6],⟨areaIndex (2,3,5),false,(329997/500000)⟩⟩, .regular ⟨.polynomial 33,[37],⟨areaIndex (2,4,5),false,(869647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[122, 30, 34, 162, 60, 155, 11],⟨areaIndex (1,7,8),true,(125957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[2, 141, 32, 17, 76, 5],⟨areaIndex (3,4,8),false,(51403/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[2, 38, 11, 150, 152, 144, 46],⟨areaIndex (3,7,9),true,(30247/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[3, 39, 12, 151, 30, 139],⟨areaIndex (4,7,9),true,(24313/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[4, 34, 35, 14, 6, 18],⟨areaIndex (0,5,8),true,(28091/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[5, 35, 36, 15, 155, 147, 49],⟨areaIndex (3,8,9),true,(2369/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[10, 42, 147, 150, 175, 174, 8],⟨areaIndex (0,2,7),true,(1019/3125)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[11, 43, 148, 151, 49, 20, 50],⟨areaIndex (1,2,7),true,(57349/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[6, 143, 146, 152, 182, 181, 67],⟨areaIndex (0,1,7),true,(31263/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,9, false⟩,[7, 144, 147, 153, 37, 21, 12],⟨areaIndex (1,7,9),true,(223587/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(223587/1000000)⟩, ⟨areaIndex (0,1,7),true,(31263/250000)⟩, ⟨areaIndex (1,2,7),true,(57349/250000)⟩,
   ⟨areaIndex (0,2,7),true,(1019/3125)⟩, ⟨areaIndex (3,8,9),true,(2369/12500)⟩, ⟨areaIndex (0,5,8),true,(28091/250000)⟩,
   ⟨areaIndex (4,7,9),true,(24313/250000)⟩, ⟨areaIndex (3,7,9),true,(30247/250000)⟩, ⟨areaIndex (3,4,8),false,(51403/125000)⟩,
   ⟨areaIndex (1,7,8),true,(125957/1000000)⟩, ⟨areaIndex (2,4,5),false,(869647/1000000)⟩, ⟨areaIndex (2,3,5),false,(329997/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[15, 141, 4, 150, 184, 182, 180],⟨areaIndex (0,1,8),true,(3221/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[16, 142, 5, 151, 168, 37],⟨areaIndex (1,5,8),true,(29579/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[17, 143, 6, 152, 50, 12, 39],⟨areaIndex (2,4,8),false,(525117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[18, 144, 7, 153, 17, 96],⟨areaIndex (3,4,8),false,(94039/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[19, 145, 8, 154, 22, 150],⟨areaIndex (4,5,8),true,(178147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[20, 146, 9, 155, 157, 97],⟨areaIndex (4,8,9),false,(499663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[98, 147, 23, 1, 184, 18, 183],⟨areaIndex (0,2,8),true,(244863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,4,5, false⟩,[1, 38, 13, 152, 2, 153],⟨areaIndex (4,5,7),true,(40961/250000)⟩⟩,
   .regular ⟨.polynomial 65,[11, 181, 166],⟨areaIndex (0,2,4),true,(6401/12500)⟩⟩, .regular ⟨.polynomial 66,[36, 14, 159],⟨areaIndex (0,3,5),true,(95879/250000)⟩⟩,
   .regular ⟨.polynomial 34,[182, 15, 5],⟨areaIndex (0,4,5),true,(383511/1000000)⟩⟩, .regular ⟨.polynomial 0,[13, 176, 169],⟨areaIndex (1,2,4),true,(103849/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(103849/250000)⟩, ⟨areaIndex (0,4,5),true,(383511/1000000)⟩, ⟨areaIndex (0,3,5),true,(95879/250000)⟩,
   ⟨areaIndex (0,2,4),true,(6401/12500)⟩, ⟨areaIndex (4,5,7),true,(40961/250000)⟩, ⟨areaIndex (0,2,8),true,(244863/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(499663/1000000)⟩, ⟨areaIndex (4,5,8),true,(178147/1000000)⟩, ⟨areaIndex (3,4,8),false,(94039/250000)⟩,
   ⟨areaIndex (2,4,8),false,(525117/1000000)⟩, ⟨areaIndex (1,5,8),true,(29579/250000)⟩, ⟨areaIndex (0,1,8),true,(3221/31250)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 35,[40, 10, 7],⟨areaIndex (1,4,5),true,(402787/1000000)⟩⟩, .regular ⟨.polynomial 67,[178, 13, 19],⟨areaIndex (1,4,9),true,(413839/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 23, 156],⟨areaIndex (1,5,7),true,(337273/1000000)⟩⟩, .regular ⟨.polynomial 38,[169, 166, 7],⟨areaIndex (3,4,5),true,(87461/250000)⟩⟩,
   .regular ⟨.polynomial 39,[166, 20, 157],⟨areaIndex (3,5,9),true,(2347/6250)⟩⟩, .regular ⟨.polynomial 68,[162, 23, 48],⟨areaIndex (4,8,9),true,(61957/200000)⟩⟩,
   .regular ⟨.polynomial 3,[203, 177, 30, 6, 154],⟨areaIndex (1,2,5),true,(24339/100000)⟩⟩, .regular ⟨.polynomial 69,[31, 56, 196, 178, 155],⟨areaIndex (2,5,9),true,(63329/500000)⟩⟩,
   .regular ⟨.polynomial 40,[1, 180, 188, 181, 114],⟨areaIndex (1,2,3),true,(101569/500000)⟩⟩, .regular ⟨.polynomial 43,[180, 173, 58, 5, 113],⟨areaIndex (2,3,4),true,(13987/100000)⟩⟩,
   .regular ⟨.polynomial 44,[180, 168, 59, 14, 32],⟨areaIndex (4,7,9),true,(98723/1000000)⟩⟩, .regular ⟨.polynomial 45,[18, 0, 169, 168, 17],⟨areaIndex (4,5,7),true,(164369/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(164369/1000000)⟩, ⟨areaIndex (4,7,9),true,(98723/1000000)⟩, ⟨areaIndex (2,3,4),true,(13987/100000)⟩,
   ⟨areaIndex (1,2,3),true,(101569/500000)⟩, ⟨areaIndex (2,5,9),true,(63329/500000)⟩, ⟨areaIndex (1,2,5),true,(24339/100000)⟩,
   ⟨areaIndex (4,8,9),true,(61957/200000)⟩, ⟨areaIndex (3,5,9),true,(2347/6250)⟩, ⟨areaIndex (3,4,5),true,(87461/250000)⟩,
   ⟨areaIndex (1,5,7),true,(337273/1000000)⟩, ⟨areaIndex (1,4,9),true,(413839/1000000)⟩, ⟨areaIndex (1,4,5),true,(402787/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 46,[36, 170, 13, 4, 34],⟨areaIndex (0,5,9),true,(342797/1000000)⟩⟩, .regular ⟨.polynomial 70,[15, 166, 0, 175, 40],⟨areaIndex (0,5,8),true,(25027/200000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 172, 13, 6, 36],⟨areaIndex (1,5,9),true,(126447/500000)⟩⟩, .regular ⟨.polynomial 49,[194, 168, 0, 177, 42],⟨areaIndex (1,5,8),true,(121809/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[187, 169, 8, 23, 120],⟨areaIndex (2,5,8),true,(110709/1000000)⟩⟩, .regular ⟨.polynomial 51,[13, 170, 179, 175, 44],⟨areaIndex (4,5,8),true,(89921/500000)⟩⟩,
   .regular ⟨.polynomial 53,[198, 13, 3, 190, 124],⟨areaIndex (1,3,9),true,(47747/250000)⟩⟩, .regular ⟨.polynomial 54,[191, 177, 11, 183, 46],⟨areaIndex (2,4,9),true,(14139/100000)⟩⟩,
   .regular ⟨.polynomial 55,[19, 209, 178, 217, 18, 44, 168],⟨areaIndex (1,5,9),true,(2283/8000)⟩⟩, .regular ⟨.polynomial 71,[200, 191, 184, 21, 18, 11, 43],⟨areaIndex (1,3,7),true,(14723/100000)⟩⟩,
   .regular ⟨.polynomial 56,[19, 2, 50, 22, 1, 192, 44],⟨areaIndex (1,7,9),true,(231293/1000000)⟩⟩, .regular ⟨.polynomial 11,[193, 185, 180, 196, 55, 186, 49],⟨areaIndex (2,7,8),true,(18569/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(18569/125000)⟩, ⟨areaIndex (1,7,9),true,(231293/1000000)⟩, ⟨areaIndex (1,3,7),true,(14723/100000)⟩,
   ⟨areaIndex (1,5,9),true,(2283/8000)⟩, ⟨areaIndex (2,4,9),true,(14139/100000)⟩, ⟨areaIndex (1,3,9),true,(47747/250000)⟩,
   ⟨areaIndex (4,5,8),true,(89921/500000)⟩, ⟨areaIndex (2,5,8),true,(110709/1000000)⟩, ⟨areaIndex (1,5,8),true,(121809/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(126447/500000)⟩, ⟨areaIndex (0,5,8),true,(25027/200000)⟩, ⟨areaIndex (0,5,9),true,(342797/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 12,[181, 19, 18, 187, 13, 186, 50],⟨areaIndex (7,8,9),true,(27773/200000)⟩⟩, .regular ⟨.polynomial 58,[28, 185, 209, 66, 30, 191, 34],⟨areaIndex (0,3,7),true,(78543/500000)⟩⟩,
   .regular ⟨.polynomial 59,[197, 45, 18, 192, 6, 189, 130],⟨areaIndex (2,3,7),true,(138401/1000000)⟩⟩, .regular ⟨.polynomial 13,[223, 9, 206, 211, 221, 192, 172],⟨areaIndex (1,4,8),true,(21691/200000)⟩⟩,
   .regular ⟨.polynomial 60,[65, 181, 193, 15, 212, 23, 132],⟨areaIndex (0,3,8),true,(204461/1000000)⟩⟩, .regular ⟨.polynomial 14,[3, 214, 195],⟨areaIndex (0,3,4),true,(171543/500000)⟩⟩,
   .regular ⟨.polynomial 15,[214, 16, 12],⟨areaIndex (0,4,5),true,(397977/1000000)⟩⟩, .regular ⟨.polynomial 72,[9, 208, 197],⟨areaIndex (1,3,4),true,(33323/100000)⟩⟩,
   .regular ⟨.polynomial 62,[209, 9, 21],⟨areaIndex (1,4,9),true,(52877/125000)⟩⟩, .regular ⟨.polynomial 63,[17, 54, 187],⟨areaIndex (1,5,7),true,(170383/500000)⟩⟩,
   .regular ⟨.polynomial 18,[204, 10, 191],⟨areaIndex (2,4,8),true,(41819/125000)⟩⟩, .regular ⟨.polynomial 19,[18, 11, 189],⟨areaIndex (2,5,7),true,(352261/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(352261/1000000)⟩, ⟨areaIndex (2,4,8),true,(41819/125000)⟩, ⟨areaIndex (1,5,7),true,(170383/500000)⟩,
   ⟨areaIndex (1,4,9),true,(52877/125000)⟩, ⟨areaIndex (1,3,4),true,(33323/100000)⟩, ⟨areaIndex (0,4,5),true,(397977/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(171543/500000)⟩, ⟨areaIndex (0,3,8),true,(204461/1000000)⟩, ⟨areaIndex (1,4,8),true,(21691/200000)⟩,
   ⟨areaIndex (2,3,7),true,(138401/1000000)⟩, ⟨areaIndex (0,3,7),true,(78543/500000)⟩, ⟨areaIndex (7,8,9),true,(27773/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 20,[202, 199, 24],⟨areaIndex (3,4,5),true,(350369/1000000)⟩⟩, .regular ⟨.polynomial 22,[194, 26, 12],⟨areaIndex (4,8,9),true,(82647/250000)⟩⟩,
   .regular ⟨.polynomial 23,[192, 191, 13],⟨areaIndex (5,7,9),true,(64973/200000)⟩⟩, .regular ⟨.polynomial 24,[19],⟨areaIndex (2,4,5),false,(85861/100000)⟩⟩,
   .regular ⟨.polynomial 27,[3],⟨areaIndex (3,5,9),false,(529429/1000000)⟩⟩, .regular ⟨.polynomial 27,[36],⟨areaIndex (3,4,5),false,(252139/500000)⟩⟩,
   .support 73 ⟨areaIndex (1,2,4), areaIndex (2,4,8), areaIndex (1,2,8), (1023/1000)⟩ [42, 51] ⟨areaIndex (1,2,8),true,(25271/125000)⟩, .support 64 ⟨areaIndex (1,4,9), areaIndex (4,8,9), areaIndex (1,8,9), (1023/1000)⟩ [10, 49] ⟨areaIndex (1,8,9),true,(108201/500000)⟩,
   .regular ⟨.polynomial 31,[13],⟨areaIndex (0,2,5),true,(397977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[189, 27, 31, 229, 241, 13, 224],⟨areaIndex (1,3,8),true,(108641/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[190, 28, 32, 230, 59, 223, 12],⟨areaIndex (1,7,8),true,(26051/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 35, 11, 217, 219, 211, 42],⟨areaIndex (3,7,9),true,(123601/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(123601/1000000)⟩, ⟨areaIndex (1,7,8),true,(26051/200000)⟩, ⟨areaIndex (1,3,8),true,(108641/500000)⟩,
   ⟨areaIndex (0,2,5),true,(397977/1000000)⟩, ⟨areaIndex (1,8,9),true,(108201/500000)⟩, ⟨areaIndex (1,2,8),true,(25271/125000)⟩,
   ⟨areaIndex (3,4,5),false,(252139/500000)⟩, ⟨areaIndex (3,5,9),false,(529429/1000000)⟩, ⟨areaIndex (2,4,5),false,(85861/100000)⟩,
   ⟨areaIndex (5,7,9),true,(64973/200000)⟩, ⟨areaIndex (4,8,9),true,(82647/250000)⟩, ⟨areaIndex (3,4,5),true,(350369/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[8, 36, 12, 218, 28, 206],⟨areaIndex (4,7,9),true,(102237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[9, 31, 32, 14, 4, 18],⟨areaIndex (0,5,8),true,(67337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[10, 32, 33, 15, 222, 214, 45],⟨areaIndex (3,8,9),true,(101541/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[9, 39, 214, 217, 242, 54, 6],⟨areaIndex (0,2,7),true,(1687/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[60, 209, 212, 218, 248, 247, 63],⟨areaIndex (0,1,7),true,(63731/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,2, false⟩,[61, 210, 213, 219, 44, 53, 10],⟨areaIndex (1,2,7),true,(2041/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,1,9, false⟩,[62, 211, 214, 220, 35, 21, 10],⟨areaIndex (1,7,9),true,(254637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[14, 208, 4, 217, 234, 34],⟨areaIndex (1,5,8),true,(129899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[15, 209, 5, 218, 46, 16, 36],⟨areaIndex (2,4,8),false,(126889/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[16, 210, 6, 219, 15, 162],⟨areaIndex (3,4,8),false,(44969/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[17, 211, 7, 220, 21, 216],⟨areaIndex (4,5,8),true,(91727/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[18, 212, 8, 221, 223, 163],⟨areaIndex (4,8,9),false,(494043/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(494043/1000000)⟩, ⟨areaIndex (4,5,8),true,(91727/500000)⟩, ⟨areaIndex (3,4,8),false,(44969/125000)⟩,
   ⟨areaIndex (2,4,8),false,(126889/250000)⟩, ⟨areaIndex (1,5,8),true,(129899/1000000)⟩, ⟨areaIndex (1,7,9),true,(254637/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(2041/8000)⟩, ⟨areaIndex (0,1,7),true,(63731/500000)⟩, ⟨areaIndex (0,2,7),true,(1687/5000)⟩,
   ⟨areaIndex (3,8,9),true,(101541/500000)⟩, ⟨areaIndex (0,5,8),true,(67337/500000)⟩, ⟨areaIndex (4,7,9),true,(102237/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[164, 213, 22, 1, 63, 15, 249],⟨areaIndex (0,2,8),true,(270677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,4,5, false⟩,[1, 36, 12, 218, 2, 219],⟨areaIndex (4,5,7),true,(42151/250000)⟩⟩,
   .regular ⟨.polynomial 65,[10, 247, 232],⟨areaIndex (0,2,4),true,(2617/5000)⟩⟩, .regular ⟨.polynomial 66,[34, 13, 225],⟨areaIndex (0,3,5),true,(86427/200000)⟩⟩,
   .regular ⟨.polynomial 34,[248, 14, 5],⟨areaIndex (0,4,5),true,(51391/125000)⟩⟩, .regular ⟨.polynomial 0,[11, 242, 235],⟨areaIndex (1,2,4),true,(3529/8000)⟩⟩,
   .regular ⟨.polynomial 35,[38, 10, 7],⟨areaIndex (1,4,5),true,(26363/62500)⟩⟩, .regular ⟨.polynomial 67,[244, 12, 18],⟨areaIndex (1,4,9),true,(224937/500000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 21, 222],⟨areaIndex (1,5,7),true,(176577/500000)⟩⟩, .regular ⟨.polynomial 38,[235, 232, 7],⟨areaIndex (3,4,5),true,(88651/250000)⟩⟩,
   .regular ⟨.polynomial 39,[232, 19, 223],⟨areaIndex (3,5,9),true,(194541/500000)⟩⟩, .regular ⟨.polynomial 68,[228, 22, 46],⟨areaIndex (4,8,9),true,(167051/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(167051/500000)⟩, ⟨areaIndex (3,5,9),true,(194541/500000)⟩, ⟨areaIndex (3,4,5),true,(88651/250000)⟩,
   ⟨areaIndex (1,5,7),true,(176577/500000)⟩, ⟨areaIndex (1,4,9),true,(224937/500000)⟩, ⟨areaIndex (1,4,5),true,(26363/62500)⟩,
   ⟨areaIndex (1,2,4),true,(3529/8000)⟩, ⟨areaIndex (0,4,5),true,(51391/125000)⟩, ⟨areaIndex (0,3,5),true,(86427/200000)⟩,
   ⟨areaIndex (0,2,4),true,(2617/5000)⟩, ⟨areaIndex (4,5,7),true,(42151/250000)⟩, ⟨areaIndex (0,2,8),true,(270677/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 3,[269, 243, 27, 6, 220],⟨areaIndex (1,2,5),true,(68299/250000)⟩⟩, .regular ⟨.polynomial 69,[28, 53, 262, 244, 221],⟨areaIndex (2,5,9),true,(27493/200000)⟩⟩,
   .regular ⟨.polynomial 40,[1, 246, 254, 247, 180],⟨areaIndex (1,2,3),true,(212197/1000000)⟩⟩, .regular ⟨.polynomial 43,[246, 239, 55, 5, 179],⟨areaIndex (2,3,4),true,(72877/500000)⟩⟩,
   .regular ⟨.polynomial 44,[246, 234, 56, 14, 36],⟨areaIndex (4,7,9),true,(51467/500000)⟩⟩, .regular ⟨.polynomial 45,[18, 0, 235, 234, 17],⟨areaIndex (4,5,7),true,(168863/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[33, 236, 13, 4, 38],⟨areaIndex (0,5,9),true,(31/80)⟩⟩, .regular ⟨.polynomial 70,[15, 232, 0, 241, 38],⟨areaIndex (0,5,8),true,(143977/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 238, 13, 6, 40],⟨areaIndex (1,5,9),true,(288351/1000000)⟩⟩, .regular ⟨.polynomial 49,[260, 234, 0, 243, 40],⟨areaIndex (1,5,8),true,(65211/500000)⟩⟩,
   .regular ⟨.polynomial 50,[253, 235, 8, 23, 186],⟨areaIndex (2,5,8),true,(114083/1000000)⟩⟩, .regular ⟨.polynomial 51,[13, 236, 245, 241, 42],⟨areaIndex (4,5,8),true,(92099/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(92099/500000)⟩, ⟨areaIndex (2,5,8),true,(114083/1000000)⟩, ⟨areaIndex (1,5,8),true,(65211/500000)⟩,
   ⟨areaIndex (1,5,9),true,(288351/1000000)⟩, ⟨areaIndex (0,5,8),true,(143977/1000000)⟩, ⟨areaIndex (0,5,9),true,(31/80)⟩,
   ⟨areaIndex (4,5,7),true,(168863/1000000)⟩, ⟨areaIndex (4,7,9),true,(51467/500000)⟩, ⟨areaIndex (2,3,4),true,(72877/500000)⟩,
   ⟨areaIndex (1,2,3),true,(212197/1000000)⟩, ⟨areaIndex (2,5,9),true,(27493/200000)⟩, ⟨areaIndex (1,2,5),true,(68299/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 53,[264, 13, 3, 256, 190],⟨areaIndex (1,3,9),true,(102943/500000)⟩⟩, .regular ⟨.polynomial 54,[257, 243, 11, 249, 44],⟨areaIndex (2,4,9),true,(29211/200000)⟩⟩,
   .regular ⟨.polynomial 55,[19, 275, 244, 283, 18, 41, 234],⟨areaIndex (1,5,9),true,(160897/500000)⟩⟩, .regular ⟨.polynomial 74,[247, 21, 40, 11, 41, 257, 30],⟨areaIndex (1,3,7),true,(31609/200000)⟩⟩,
   .regular ⟨.polynomial 56,[19, 2, 49, 22, 1, 258, 48],⟨areaIndex (1,7,9),true,(261833/1000000)⟩⟩, .regular ⟨.polynomial 11,[259, 251, 246, 262, 54, 252, 47],⟨areaIndex (2,7,8),true,(157229/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[247, 19, 18, 253, 13, 252, 48],⟨areaIndex (7,8,9),true,(76177/500000)⟩⟩, .regular ⟨.polynomial 58,[28, 251, 275, 64, 30, 257, 34],⟨areaIndex (0,3,7),true,(85429/500000)⟩⟩,
   .regular ⟨.polynomial 59,[263, 44, 18, 258, 6, 255, 196],⟨areaIndex (2,3,7),true,(28507/200000)⟩⟩, .regular ⟨.polynomial 13,[289, 9, 272, 277, 287, 258, 238],⟨areaIndex (1,4,8),true,(21841/200000)⟩⟩,
   .regular ⟨.polynomial 60,[64, 247, 259, 15, 278, 23, 198],⟨areaIndex (0,3,8),true,(4479/20000)⟩⟩, .regular ⟨.polynomial 61,[19, 248, 260, 21, 60, 24, 199],⟨areaIndex (2,3,8),true,(231413/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(231413/1000000)⟩, ⟨areaIndex (0,3,8),true,(4479/20000)⟩, ⟨areaIndex (1,4,8),true,(21841/200000)⟩,
   ⟨areaIndex (2,3,7),true,(28507/200000)⟩, ⟨areaIndex (0,3,7),true,(85429/500000)⟩, ⟨areaIndex (7,8,9),true,(76177/500000)⟩,
   ⟨areaIndex (2,7,8),true,(157229/1000000)⟩, ⟨areaIndex (1,7,9),true,(261833/1000000)⟩, ⟨areaIndex (1,3,7),true,(31609/200000)⟩,
   ⟨areaIndex (1,5,9),true,(160897/500000)⟩, ⟨areaIndex (2,4,9),true,(29211/200000)⟩, ⟨areaIndex (1,3,9),true,(102943/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 14,[4, 281, 262],⟨areaIndex (0,3,4),true,(178429/500000)⟩⟩, .regular ⟨.polynomial 75,[2, 17, 259],⟨areaIndex (0,3,5),true,(460927/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[282, 18, 14],⟨areaIndex (0,4,5),true,(16847/40000)⟩⟩, .regular ⟨.polynomial 72,[11, 276, 265],⟨areaIndex (1,3,4),true,(68809/200000)⟩⟩,
   .regular ⟨.polynomial 62,[277, 11, 23],⟨areaIndex (1,4,9),true,(457767/1000000)⟩⟩, .regular ⟨.polynomial 63,[19, 54, 255],⟨areaIndex (1,5,7),true,(353677/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[272, 12, 259],⟨areaIndex (2,4,8),true,(343229/1000000)⟩⟩, .regular ⟨.polynomial 19,[20, 13, 257],⟨areaIndex (2,5,7),true,(45539/125000)⟩⟩,
   .regular ⟨.polynomial 20,[270, 267, 26],⟨areaIndex (3,4,5),true,(354863/1000000)⟩⟩, .regular ⟨.polynomial 22,[262, 28, 14],⟨areaIndex (4,8,9),true,(5442/15625)⟩⟩,
   .regular ⟨.polynomial 23,[260, 259, 15],⟨areaIndex (5,7,9),true,(169177/500000)⟩⟩, .regular ⟨.polynomial 24,[21],⟨areaIndex (2,4,5),false,(170789/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(170789/200000)⟩, ⟨areaIndex (5,7,9),true,(169177/500000)⟩, ⟨areaIndex (4,8,9),true,(5442/15625)⟩,
   ⟨areaIndex (3,4,5),true,(354863/1000000)⟩, ⟨areaIndex (2,5,7),true,(45539/125000)⟩, ⟨areaIndex (2,4,8),true,(343229/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(353677/1000000)⟩, ⟨areaIndex (1,4,9),true,(457767/1000000)⟩, ⟨areaIndex (1,3,4),true,(68809/200000)⟩,
   ⟨areaIndex (0,4,5),true,(16847/40000)⟩, ⟨areaIndex (0,3,5),true,(460927/1000000)⟩, ⟨areaIndex (0,3,4),true,(178429/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 27,[3],⟨areaIndex (3,5,9),false,(104987/200000)⟩⟩, .regular ⟨.polynomial 27,[38],⟨areaIndex (3,4,5),false,(122679/250000)⟩⟩,
   .support 73 ⟨areaIndex (1,2,4), areaIndex (2,4,8), areaIndex (1,2,8), (1023/1000)⟩ [44, 53] ⟨areaIndex (1,2,8),true,(222263/1000000)⟩, .support 64 ⟨areaIndex (1,4,9), areaIndex (4,8,9), areaIndex (1,8,9), (1023/1000)⟩ [10, 51] ⟨areaIndex (1,8,9),true,(47339/200000)⟩,
   .regular ⟨.polynomial 31,[13],⟨areaIndex (0,2,5),true,(16847/40000)⟩⟩, .regular ⟨.polynomial 32,[8],⟨areaIndex (2,3,5),false,(645137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[258, 30, 34, 298, 310, 14, 293],⟨areaIndex (1,3,8),true,(8949/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[259, 31, 35, 299, 62, 292, 13],⟨areaIndex (1,7,8),true,(132563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[2, 278, 33, 20, 313, 312, 310],⟨areaIndex (0,1,8),true,(51669/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[9, 39, 13, 287, 289, 281, 46],⟨areaIndex (3,7,9),true,(25049/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[10, 40, 14, 288, 32, 276],⟨areaIndex (4,7,9),true,(52231/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[11, 35, 36, 16, 291, 283, 48],⟨areaIndex (3,8,9),true,(42401/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(42401/200000)⟩, ⟨areaIndex (4,7,9),true,(52231/500000)⟩, ⟨areaIndex (3,7,9),true,(25049/200000)⟩,
   ⟨areaIndex (0,1,8),true,(51669/500000)⟩, ⟨areaIndex (1,7,8),true,(132563/1000000)⟩, ⟨areaIndex (1,3,8),true,(8949/40000)⟩,
   ⟨areaIndex (2,3,5),false,(645137/1000000)⟩, ⟨areaIndex (0,2,5),true,(16847/40000)⟩, ⟨areaIndex (1,8,9),true,(47339/200000)⟩,
   ⟨areaIndex (1,2,8),true,(222263/1000000)⟩, ⟨areaIndex (3,4,5),false,(122679/250000)⟩, ⟨areaIndex (3,5,9),false,(104987/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[10, 42, 283, 286, 311, 57, 7],⟨areaIndex (0,2,7),true,(172921/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[63, 278, 281, 287, 317, 316, 4],⟨areaIndex (0,1,7),true,(128703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,1,2, false⟩,[64, 279, 282, 288, 47, 56, 11],⟨areaIndex (1,2,7),true,(273979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,9, false⟩,[65, 280, 283, 289, 38, 22, 11],⟨areaIndex (1,7,9),true,(69741/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[15, 277, 4, 286, 26, 45],⟨areaIndex (0,5,8),true,(150311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[16, 278, 5, 287, 304, 38],⟨areaIndex (1,5,8),true,(137463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[17, 279, 6, 288, 50, 18, 40],⟨areaIndex (2,4,8),false,(499669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[18, 280, 7, 289, 17, 232],⟨areaIndex (3,4,8),false,(174879/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[19, 281, 8, 290, 23, 286],⟨areaIndex (4,5,8),true,(185821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[20, 282, 9, 291, 293, 233],⟨areaIndex (4,8,9),false,(30721/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[234, 283, 24, 1, 67, 17, 319],⟨areaIndex (0,2,8),true,(57829/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[235, 284, 25, 2, 302, 57],⟨areaIndex (2,5,8),true,(1789/15625)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(1789/15625)⟩, ⟨areaIndex (0,2,8),true,(57829/200000)⟩, ⟨areaIndex (4,8,9),false,(30721/62500)⟩,
   ⟨areaIndex (4,5,8),true,(185821/1000000)⟩, ⟨areaIndex (3,4,8),false,(174879/500000)⟩, ⟨areaIndex (2,4,8),false,(499669/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(137463/1000000)⟩, ⟨areaIndex (0,5,8),true,(150311/1000000)⟩, ⟨areaIndex (1,7,9),true,(69741/250000)⟩,
   ⟨areaIndex (1,2,7),true,(273979/1000000)⟩, ⟨areaIndex (0,1,7),true,(128703/1000000)⟩, ⟨areaIndex (0,2,7),true,(172921/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,4,5, false⟩,[2, 41, 13, 289, 3, 290],⟨areaIndex (4,5,7),true,(170797/1000000)⟩⟩, .regular ⟨.polynomial 65,[12, 318, 303],⟨areaIndex (0,2,4),true,(265921/500000)⟩⟩,
   .regular ⟨.polynomial 66,[39, 9, 296],⟨areaIndex (0,3,5),true,(467261/1000000)⟩⟩, .regular ⟨.polynomial 34,[319, 10, 6],⟨areaIndex (0,4,5),true,(107283/250000)⟩⟩,
   .regular ⟨.polynomial 0,[13, 313, 306],⟨areaIndex (1,2,4),true,(459979/1000000)⟩⟩, .regular ⟨.polynomial 76,[22, 11, 299],⟨areaIndex (1,3,5),true,(113547/250000)⟩⟩,
   .regular ⟨.polynomial 35,[44, 12, 9],⟨areaIndex (1,4,5),true,(432489/1000000)⟩⟩, .regular ⟨.polynomial 67,[316, 15, 20],⟨areaIndex (1,4,9),true,(238213/500000)⟩⟩,
   .regular ⟨.polynomial 36,[14, 24, 294],⟨areaIndex (1,5,7),true,(181513/500000)⟩⟩, .regular ⟨.polynomial 77,[45, 9, 303],⟨areaIndex (2,3,5),true,(438909/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[308, 305, 9],⟨areaIndex (3,4,5),true,(356797/1000000)⟩⟩, .regular ⟨.polynomial 39,[305, 23, 296],⟨areaIndex (3,5,9),true,(79601/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(79601/200000)⟩, ⟨areaIndex (3,4,5),true,(356797/1000000)⟩, ⟨areaIndex (2,3,5),true,(438909/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(181513/500000)⟩, ⟨areaIndex (1,4,9),true,(238213/500000)⟩, ⟨areaIndex (1,4,5),true,(432489/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(113547/250000)⟩, ⟨areaIndex (1,2,4),true,(459979/1000000)⟩, ⟨areaIndex (0,4,5),true,(107283/250000)⟩,
   ⟨areaIndex (0,3,5),true,(467261/1000000)⟩, ⟨areaIndex (0,2,4),true,(265921/500000)⟩, ⟨areaIndex (4,5,7),true,(170797/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 68,[301, 25, 53],⟨areaIndex (4,8,9),true,(43727/125000)⟩⟩, .regular ⟨.polynomial 3,[342, 316, 32, 8, 293],⟨areaIndex (1,2,5),true,(73469/250000)⟩⟩,
   .regular ⟨.polynomial 69,[33, 60, 335, 317, 294],⟨areaIndex (2,5,9),true,(143433/1000000)⟩⟩, .regular ⟨.polynomial 40,[1, 319, 327, 5, 253],⟨areaIndex (1,2,3),true,(222709/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[343, 3, 332, 8, 291],⟨areaIndex (1,4,8),true,(111327/1000000)⟩⟩, .regular ⟨.polynomial 43,[320, 313, 63, 6, 253],⟨areaIndex (2,3,4),true,(18533/125000)⟩⟩,
   .regular ⟨.polynomial 44,[320, 308, 64, 17, 42],⟨areaIndex (4,7,9),true,(104793/1000000)⟩⟩, .regular ⟨.polynomial 45,[22, 0, 309, 308, 21],⟨areaIndex (4,5,7),true,(85461/500000)⟩⟩,
   .regular ⟨.polynomial 46,[39, 310, 16, 5, 44],⟨areaIndex (0,5,9),true,(414367/1000000)⟩⟩, .regular ⟨.polynomial 70,[18, 306, 0, 315, 44],⟨areaIndex (0,5,8),true,(156193/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 307, 67, 316, 45],⟨areaIndex (1,5,8),true,(34369/250000)⟩⟩, .regular ⟨.polynomial 50,[326, 308, 8, 26, 259],⟨areaIndex (2,5,8),true,(57953/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(57953/500000)⟩, ⟨areaIndex (1,5,8),true,(34369/250000)⟩, ⟨areaIndex (0,5,8),true,(156193/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(414367/1000000)⟩, ⟨areaIndex (4,5,7),true,(85461/500000)⟩, ⟨areaIndex (4,7,9),true,(104793/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(18533/125000)⟩, ⟨areaIndex (1,4,8),true,(111327/1000000)⟩, ⟨areaIndex (1,2,3),true,(222709/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(143433/1000000)⟩, ⟨areaIndex (1,2,5),true,(73469/250000)⟩, ⟨areaIndex (4,8,9),true,(43727/125000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 51,[13, 309, 318, 314, 47],⟨areaIndex (4,5,8),true,(46541/250000)⟩⟩, .regular ⟨.polynomial 53,[337, 13, 70, 329, 263],⟨areaIndex (1,3,9),true,(109381/500000)⟩⟩,
   .regular ⟨.polynomial 54,[330, 316, 11, 322, 49],⟨areaIndex (2,4,9),true,(148363/1000000)⟩⟩, .regular ⟨.polynomial 55,[20, 348, 317, 356, 19, 46, 307],⟨areaIndex (1,5,9),true,(86881/250000)⟩⟩,
   .regular ⟨.polynomial 74,[320, 23, 44, 10, 45, 330, 33],⟨areaIndex (1,3,7),true,(166587/1000000)⟩⟩, .regular ⟨.polynomial 56,[20, 2, 54, 24, 1, 331, 53],⟨areaIndex (1,7,9),true,(141587/500000)⟩⟩,
   .regular ⟨.polynomial 11,[332, 324, 319, 20, 59, 325, 52],⟨areaIndex (2,7,8),true,(33171/200000)⟩⟩, .regular ⟨.polynomial 12,[320, 19, 18, 326, 12, 325, 53],⟨areaIndex (7,8,9),true,(80793/500000)⟩⟩,
   .regular ⟨.polynomial 58,[30, 324, 348, 71, 33, 330, 37],⟨areaIndex (0,3,7),true,(179333/1000000)⟩⟩, .regular ⟨.polynomial 59,[336, 47, 18, 331, 6, 328, 269],⟨areaIndex (2,3,7),true,(144963/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[69, 319, 331, 13, 350, 22, 270],⟨areaIndex (0,3,8),true,(738/3125)⟩⟩, .regular ⟨.polynomial 61,[17, 320, 332, 20, 64, 23, 271],⟨areaIndex (2,3,8),true,(24201/100000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(24201/100000)⟩, ⟨areaIndex (0,3,8),true,(738/3125)⟩, ⟨areaIndex (2,3,7),true,(144963/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(179333/1000000)⟩, ⟨areaIndex (7,8,9),true,(80793/500000)⟩, ⟨areaIndex (2,7,8),true,(33171/200000)⟩,
   ⟨areaIndex (1,7,9),true,(141587/500000)⟩, ⟨areaIndex (1,3,7),true,(166587/1000000)⟩, ⟨areaIndex (1,5,9),true,(86881/250000)⟩,
   ⟨areaIndex (2,4,9),true,(148363/1000000)⟩, ⟨areaIndex (1,3,9),true,(109381/500000)⟩, ⟨areaIndex (4,5,8),true,(46541/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 14,[3, 353, 334],⟨areaIndex (0,3,4),true,(365333/1000000)⟩⟩, .regular ⟨.polynomial 75,[2, 15, 331],⟨areaIndex (0,3,5),true,(485353/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[354, 16, 13],⟨areaIndex (0,4,5),true,(435357/1000000)⟩⟩, .regular ⟨.polynomial 72,[10, 348, 337],⟨areaIndex (1,3,4),true,(352587/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[57, 17, 334],⟨areaIndex (1,3,5),true,(454201/1000000)⟩⟩, .regular ⟨.polynomial 62,[350, 11, 22],⟨areaIndex (1,4,9),true,(480967/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[19, 58, 328],⟨areaIndex (1,5,7),true,(363039/1000000)⟩⟩, .regular ⟨.polynomial 18,[345, 12, 332],⟨areaIndex (2,4,8),true,(70371/200000)⟩⟩,
   .regular ⟨.polynomial 19,[20, 13, 330],⟨areaIndex (2,5,7),true,(374761/1000000)⟩⟩, .regular ⟨.polynomial 20,[343, 340, 25],⟨areaIndex (3,4,5),true,(178461/500000)⟩⟩,
   .regular ⟨.polynomial 22,[335, 27, 14],⟨areaIndex (4,8,9),true,(359379/1000000)⟩⟩, .regular ⟨.polynomial 23,[333, 332, 15],⟨areaIndex (5,7,9),true,(173793/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(173793/500000)⟩, ⟨areaIndex (4,8,9),true,(359379/1000000)⟩, ⟨areaIndex (3,4,5),true,(178461/500000)⟩,
   ⟨areaIndex (2,5,7),true,(374761/1000000)⟩, ⟨areaIndex (2,4,8),true,(70371/200000)⟩, ⟨areaIndex (1,5,7),true,(363039/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(480967/1000000)⟩, ⟨areaIndex (1,3,5),true,(454201/1000000)⟩, ⟨areaIndex (1,3,4),true,(352587/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(435357/1000000)⟩, ⟨areaIndex (0,3,5),true,(485353/1000000)⟩, ⟨areaIndex (0,3,4),true,(365333/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 24,[21],⟨areaIndex (2,4,5),false,(851637/1000000)⟩⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (3,5,9),false,(130719/250000)⟩⟩,
   .regular ⟨.polynomial 27,[38],⟨areaIndex (3,4,5),false,(481793/1000000)⟩⟩, .support 73 ⟨areaIndex (1,2,4), areaIndex (2,4,8), areaIndex (1,2,8), (1023/1000)⟩ [46, 56] ⟨areaIndex (1,2,8),true,(235309/1000000)⟩,
   .support 80 ⟨areaIndex (1,3,4), areaIndex (3,4,8), areaIndex (1,3,8), (1023/1000)⟩ [12, 56] ⟨areaIndex (1,3,8),true,(232039/1000000)⟩, .support 64 ⟨areaIndex (1,4,9), areaIndex (4,8,9), areaIndex (1,8,9), (1023/1000)⟩ [11, 55] ⟨areaIndex (1,8,9),true,(249869/1000000)⟩,
   .regular ⟨.polynomial 31,[15],⟨areaIndex (0,2,5),true,(435357/1000000)⟩⟩, .regular ⟨.polynomial 32,[9],⟨areaIndex (2,3,5),false,(321539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[332, 31, 34, 372, 66, 365, 13],⟨areaIndex (1,7,8),true,(5363/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[1, 351, 33, 21, 386, 385, 383],⟨areaIndex (0,1,8),true,(103537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[9, 38, 13, 360, 31, 348],⟨areaIndex (4,7,9),true,(105561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[10, 34, 35, 15, 363, 355, 47],⟨areaIndex (3,8,9),true,(219013/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(219013/1000000)⟩, ⟨areaIndex (4,7,9),true,(105561/1000000)⟩, ⟨areaIndex (0,1,8),true,(103537/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(5363/40000)⟩, ⟨areaIndex (2,3,5),false,(321539/500000)⟩, ⟨areaIndex (0,2,5),true,(435357/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(249869/1000000)⟩, ⟨areaIndex (1,3,8),true,(232039/1000000)⟩, ⟨areaIndex (1,2,8),true,(235309/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(481793/1000000)⟩, ⟨areaIndex (3,5,9),false,(130719/250000)⟩, ⟨areaIndex (2,4,5),false,(851637/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[9, 40, 355, 358, 383, 58, 5],⟨areaIndex (0,2,7),true,(175819/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,9, false⟩,[10, 41, 356, 359, 365, 34, 46],⟨areaIndex (2,7,9),true,(113421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[66, 351, 354, 360, 390, 389, 4],⟨areaIndex (0,1,7),true,(129521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,2, false⟩,[67, 352, 355, 361, 47, 58, 11],⟨areaIndex (1,2,7),true,(72287/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,1,9, false⟩,[68, 353, 356, 362, 38, 22, 10],⟨areaIndex (1,7,9),true,(296753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[15, 350, 5, 359, 27, 44],⟨areaIndex (0,5,8),true,(80013/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[16, 351, 6, 360, 25, 38],⟨areaIndex (1,5,8),true,(35649/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[17, 352, 7, 361, 49, 18, 40],⟨areaIndex (2,4,8),false,(49593/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[18, 353, 8, 362, 17, 305],⟨areaIndex (3,4,8),false,(171727/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[19, 354, 9, 363, 23, 359],⟨areaIndex (4,5,8),true,(186919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[20, 355, 10, 364, 366, 306],⟨areaIndex (4,8,9),false,(245187/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[307, 356, 24, 1, 69, 16, 392],⟨areaIndex (0,2,8),true,(150623/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(150623/500000)⟩, ⟨areaIndex (4,8,9),false,(245187/500000)⟩, ⟨areaIndex (4,5,8),true,(186919/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(171727/500000)⟩, ⟨areaIndex (2,4,8),false,(49593/100000)⟩, ⟨areaIndex (1,5,8),true,(35649/250000)⟩,
   ⟨areaIndex (0,5,8),true,(80013/500000)⟩, ⟨areaIndex (1,7,9),true,(296753/1000000)⟩, ⟨areaIndex (1,2,7),true,(72287/250000)⟩,
   ⟨areaIndex (0,1,7),true,(129521/1000000)⟩, ⟨areaIndex (2,7,9),true,(113421/1000000)⟩, ⟨areaIndex (0,2,7),true,(175819/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[308, 357, 25, 2, 375, 57],⟨areaIndex (2,5,8),true,(58053/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,4,5, false⟩,[2, 41, 14, 362, 3, 363],⟨areaIndex (4,5,7),true,(34371/200000)⟩⟩,
   .regular ⟨.polynomial 65,[13, 391, 376],⟨areaIndex (0,2,4),true,(268819/500000)⟩⟩, .regular ⟨.polynomial 66,[40, 9, 369],⟨areaIndex (0,3,5),true,(244593/500000)⟩⟩,
   .regular ⟨.polynomial 34,[392, 10, 6],⟨areaIndex (0,4,5),true,(87989/200000)⟩⟩, .regular ⟨.polynomial 0,[13, 386, 379],⟨areaIndex (1,2,4),true,(118787/250000)⟩⟩,
   .regular ⟨.polynomial 76,[25, 11, 372],⟨areaIndex (1,3,5),true,(93527/200000)⟩⟩, .regular ⟨.polynomial 35,[62, 12, 9],⟨areaIndex (1,4,5),true,(220421/500000)⟩⟩,
   .regular ⟨.polynomial 67,[389, 15, 21],⟨areaIndex (1,4,9),true,(247657/500000)⟩⟩, .regular ⟨.polynomial 36,[14, 24, 367],⟨areaIndex (1,5,7),true,(369671/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[46, 9, 376],⟨areaIndex (2,3,5),true,(112779/250000)⟩⟩, .regular ⟨.polynomial 38,[381, 378, 9],⟨areaIndex (3,4,5),true,(71571/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(71571/200000)⟩, ⟨areaIndex (2,3,5),true,(112779/250000)⟩, ⟨areaIndex (1,5,7),true,(369671/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(247657/500000)⟩, ⟨areaIndex (1,4,5),true,(220421/500000)⟩, ⟨areaIndex (1,3,5),true,(93527/200000)⟩,
   ⟨areaIndex (1,2,4),true,(118787/250000)⟩, ⟨areaIndex (0,4,5),true,(87989/200000)⟩, ⟨areaIndex (0,3,5),true,(244593/500000)⟩,
   ⟨areaIndex (0,2,4),true,(268819/500000)⟩, ⟨areaIndex (4,5,7),true,(34371/200000)⟩, ⟨areaIndex (2,5,8),true,(58053/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 39,[378, 24, 369],⟨areaIndex (3,5,9),true,(405013/1000000)⟩⟩, .regular ⟨.polynomial 68,[374, 26, 53],⟨areaIndex (4,8,9),true,(360147/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[415, 389, 31, 8, 366],⟨areaIndex (1,2,5),true,(308813/1000000)⟩⟩, .regular ⟨.polynomial 81,[32, 391, 408, 4, 325],⟨areaIndex (0,2,3),true,(134709/500000)⟩⟩,
   .regular ⟨.polynomial 69,[33, 61, 409, 391, 368],⟨areaIndex (2,5,9),true,(146933/1000000)⟩⟩, .regular ⟨.polynomial 40,[2, 393, 401, 6, 327],⟨areaIndex (1,2,3),true,(115479/500000)⟩⟩,
   .regular ⟨.polynomial 78,[417, 4, 406, 9, 365],⟨areaIndex (1,4,8),true,(921/8000)⟩⟩, .regular ⟨.polynomial 82,[47, 387, 64, 388, 20],⟨areaIndex (2,3,4),true,(151141/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[394, 382, 65, 18, 43],⟨areaIndex (4,7,9),true,(26431/250000)⟩⟩, .regular ⟨.polynomial 45,[23, 0, 383, 382, 22],⟨areaIndex (4,5,7),true,(171917/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[39, 384, 17, 5, 45],⟨areaIndex (0,5,9),true,(107669/250000)⟩⟩, .regular ⟨.polynomial 70,[19, 380, 0, 389, 45],⟨areaIndex (0,5,8),true,(20451/125000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(20451/125000)⟩, ⟨areaIndex (0,5,9),true,(107669/250000)⟩, ⟨areaIndex (4,5,7),true,(171917/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(26431/250000)⟩, ⟨areaIndex (2,3,4),true,(151141/1000000)⟩, ⟨areaIndex (1,4,8),true,(921/8000)⟩,
   ⟨areaIndex (1,2,3),true,(115479/500000)⟩, ⟨areaIndex (2,5,9),true,(146933/1000000)⟩, ⟨areaIndex (0,2,3),true,(134709/500000)⟩,
   ⟨areaIndex (1,2,5),true,(308813/1000000)⟩, ⟨areaIndex (4,8,9),true,(360147/1000000)⟩, ⟨areaIndex (3,5,9),true,(405013/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 49,[17, 381, 68, 390, 46],⟨areaIndex (1,5,8),true,(72493/500000)⟩⟩, .regular ⟨.polynomial 50,[400, 382, 8, 27, 333],⟨areaIndex (2,5,8),true,(116937/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[14, 383, 392, 388, 48],⟨areaIndex (4,5,8),true,(37417/200000)⟩⟩, .regular ⟨.polynomial 83,[420, 14, 4, 403, 337],⟨areaIndex (0,3,9),true,(253983/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[412, 15, 72, 404, 338],⟨areaIndex (1,3,9),true,(28589/125000)⟩⟩, .regular ⟨.polynomial 54,[405, 391, 12, 397, 51],⟨areaIndex (2,4,9),true,(14957/100000)⟩⟩,
   .regular ⟨.polynomial 55,[22, 423, 392, 431, 21, 47, 382],⟨areaIndex (1,5,9),true,(91363/250000)⟩⟩, .regular ⟨.polynomial 74,[395, 25, 46, 11, 50, 405, 35],⟨areaIndex (1,3,7),true,(173477/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[22, 2, 56, 26, 1, 406, 55],⟨areaIndex (1,7,9),true,(149379/500000)⟩⟩, .regular ⟨.polynomial 11,[407, 399, 394, 22, 61, 400, 54],⟨areaIndex (2,7,8),true,(43237/250000)⟩⟩,
   .regular ⟨.polynomial 12,[395, 21, 20, 401, 13, 400, 55],⟨areaIndex (7,8,9),true,(33621/200000)⟩⟩, .regular ⟨.polynomial 58,[32, 399, 423, 73, 35, 405, 39],⟨areaIndex (0,3,7),true,(184497/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(184497/1000000)⟩, ⟨areaIndex (7,8,9),true,(33621/200000)⟩, ⟨areaIndex (2,7,8),true,(43237/250000)⟩,
   ⟨areaIndex (1,7,9),true,(149379/500000)⟩, ⟨areaIndex (1,3,7),true,(173477/1000000)⟩, ⟨areaIndex (1,5,9),true,(91363/250000)⟩,
   ⟨areaIndex (2,4,9),true,(14957/100000)⟩, ⟨areaIndex (1,3,9),true,(28589/125000)⟩, ⟨areaIndex (0,3,9),true,(253983/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(37417/200000)⟩, ⟨areaIndex (2,5,8),true,(116937/1000000)⟩, ⟨areaIndex (1,5,8),true,(72493/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 60,[71, 393, 405, 13, 424, 23, 344],⟨areaIndex (0,3,8),true,(243773/1000000)⟩⟩, .regular ⟨.polynomial 61,[17, 394, 406, 20, 65, 24, 345],⟨areaIndex (2,3,8),true,(15693/62500)⟩⟩,
   .regular ⟨.polynomial 84,[35, 62, 33, 48, 55, 17, 61],⟨areaIndex (0,7,9),true,(83017/250000)⟩⟩, .regular ⟨.polynomial 14,[3, 428, 409],⟨areaIndex (0,3,4),true,(370497/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[3, 16, 406],⟨areaIndex (0,3,5),true,(500381/1000000)⟩⟩, .regular ⟨.polynomial 15,[429, 17, 14],⟨areaIndex (0,4,5),true,(443693/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[431, 3, 21],⟨areaIndex (0,4,9),true,(66349/125000)⟩⟩, .regular ⟨.polynomial 72,[11, 424, 413],⟨areaIndex (1,3,4),true,(359477/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[63, 19, 410],⟨areaIndex (1,3,5),true,(18801/40000)⟩⟩, .regular ⟨.polynomial 62,[426, 12, 24],⟨areaIndex (1,4,9),true,(248741/500000)⟩⟩,
   .regular ⟨.polynomial 63,[21, 61, 404],⟨areaIndex (1,5,7),true,(372061/1000000)⟩⟩, .regular ⟨.polynomial 18,[421, 13, 408],⟨areaIndex (2,4,8),true,(89737/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(89737/250000)⟩, ⟨areaIndex (1,5,7),true,(372061/1000000)⟩, ⟨areaIndex (1,4,9),true,(248741/500000)⟩,
   ⟨areaIndex (1,3,5),true,(18801/40000)⟩, ⟨areaIndex (1,3,4),true,(359477/1000000)⟩, ⟨areaIndex (0,4,9),true,(66349/125000)⟩,
   ⟨areaIndex (0,4,5),true,(443693/1000000)⟩, ⟨areaIndex (0,3,5),true,(500381/1000000)⟩, ⟨areaIndex (0,3,4),true,(370497/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(83017/250000)⟩, ⟨areaIndex (2,3,8),true,(15693/62500)⟩, ⟨areaIndex (0,3,8),true,(243773/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 19,[22, 14, 406],⟨areaIndex (2,5,7),true,(76577/200000)⟩⟩, .regular ⟨.polynomial 20,[419, 416, 27],⟨areaIndex (3,4,5),true,(357917/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[411, 29, 15],⟨areaIndex (4,8,9),true,(366829/1000000)⟩⟩, .regular ⟨.polynomial 23,[409, 408, 16],⟨areaIndex (5,7,9),true,(70821/200000)⟩⟩,
   .regular ⟨.polynomial 27,[2],⟨areaIndex (3,5,9),false,(521881/1000000)⟩⟩, .regular ⟨.polynomial 27,[40],⟨areaIndex (3,4,5),false,(94957/200000)⟩⟩,
   .support 73 ⟨areaIndex (1,2,4), areaIndex (2,4,8), areaIndex (1,2,8), (1023/1000)⟩ [48, 58] ⟨areaIndex (1,2,8),true,(48961/200000)⟩, .support 80 ⟨areaIndex (1,3,4), areaIndex (3,4,8), areaIndex (1,3,8), (1023/1000)⟩ [11, 58] ⟨areaIndex (1,3,8),true,(238789/1000000)⟩,
   .support 64 ⟨areaIndex (1,4,9), areaIndex (4,8,9), areaIndex (1,8,9), (1023/1000)⟩ [10, 57] ⟨areaIndex (1,8,9),true,(129507/500000)⟩, .regular ⟨.polynomial 31,[15],⟨areaIndex (0,2,5),true,(443693/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[8],⟨areaIndex (2,3,5),false,(642083/1000000)⟩⟩, .regular ⟨.polynomial 33,[39],⟨areaIndex (2,4,5),false,(848859/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(848859/1000000)⟩, ⟨areaIndex (2,3,5),false,(642083/1000000)⟩, ⟨areaIndex (0,2,5),true,(443693/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(129507/500000)⟩, ⟨areaIndex (1,3,8),true,(238789/1000000)⟩, ⟨areaIndex (1,2,8),true,(48961/200000)⟩,
   ⟨areaIndex (3,4,5),false,(94957/200000)⟩, ⟨areaIndex (3,5,9),false,(521881/1000000)⟩, ⟨areaIndex (5,7,9),true,(70821/200000)⟩,
   ⟨areaIndex (4,8,9),true,(366829/1000000)⟩, ⟨areaIndex (3,4,5),true,(357917/1000000)⟩, ⟨areaIndex (2,5,7),true,(76577/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[408, 33, 36, 448, 69, 441, 13],⟨areaIndex (1,7,8),true,(135401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[2, 427, 35, 23, 462, 461, 459],⟨areaIndex (0,1,8),true,(103647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[2, 40, 13, 436, 438, 430, 49],⟨areaIndex (3,7,9),true,(127183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[3, 41, 14, 437, 33, 425],⟨areaIndex (4,7,9),true,(4253/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[4, 37, 38, 16, 440, 432, 51],⟨areaIndex (3,8,9),true,(224937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[11, 43, 432, 435, 49, 62, 7],⟨areaIndex (0,2,7),true,(356093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[12, 44, 433, 436, 38, 23, 43],⟨areaIndex (0,7,9),true,(171407/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[70, 428, 431, 437, 467, 466, 5],⟨areaIndex (0,1,7),true,(2032/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,1,2, false⟩,[71, 429, 432, 438, 50, 62, 13],⟨areaIndex (1,2,7),true,(75207/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,9, false⟩,[72, 430, 433, 439, 40, 23, 12],⟨areaIndex (1,7,9),true,(154847/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[17, 427, 5, 436, 29, 47],⟨areaIndex (0,5,8),true,(33183/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[18, 428, 6, 437, 26, 40],⟨areaIndex (1,5,8),true,(148883/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(148883/1000000)⟩, ⟨areaIndex (0,5,8),true,(33183/200000)⟩, ⟨areaIndex (1,7,9),true,(154847/500000)⟩,
   ⟨areaIndex (1,2,7),true,(75207/250000)⟩, ⟨areaIndex (0,1,7),true,(2032/15625)⟩, ⟨areaIndex (0,7,9),true,(171407/500000)⟩,
   ⟨areaIndex (0,2,7),true,(356093/1000000)⟩, ⟨areaIndex (3,8,9),true,(224937/1000000)⟩, ⟨areaIndex (4,7,9),true,(4253/40000)⟩,
   ⟨areaIndex (3,7,9),true,(127183/1000000)⟩, ⟨areaIndex (0,1,8),true,(103647/1000000)⟩, ⟨areaIndex (1,7,8),true,(135401/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[19, 429, 7, 438, 52, 12, 42],⟨areaIndex (2,4,8),false,(7699/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[20, 430, 8, 439, 19, 382],⟨areaIndex (3,4,8),false,(8467/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[21, 431, 9, 440, 24, 436],⟨areaIndex (4,5,8),true,(187453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[22, 432, 10, 441, 443, 383],⟨areaIndex (4,8,9),false,(489809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[384, 433, 25, 1, 451, 59],⟨areaIndex (2,5,8),true,(117037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,4,5, false⟩,[1, 42, 13, 438, 2, 439],⟨areaIndex (4,5,7),true,(8623/50000)⟩⟩,
   .regular ⟨.polynomial 65,[12, 467, 452],⟨areaIndex (0,2,4),true,(542093/1000000)⟩⟩, .regular ⟨.polynomial 66,[42, 8, 445],⟨areaIndex (0,3,5),true,(15709/31250)⟩⟩,
   .regular ⟨.polynomial 34,[468, 9, 5],⟨areaIndex (0,4,5),true,(13949/31250)⟩⟩, .regular ⟨.polynomial 86,[470, 14, 17],⟨areaIndex (0,4,9),true,(542139/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[13, 463, 456],⟨areaIndex (1,2,4),true,(121707/250000)⟩⟩, .regular ⟨.polynomial 76,[27, 11, 449],⟨areaIndex (1,3,5),true,(15021/31250)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(15021/31250)⟩, ⟨areaIndex (1,2,4),true,(121707/250000)⟩, ⟨areaIndex (0,4,9),true,(542139/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(13949/31250)⟩, ⟨areaIndex (0,3,5),true,(15709/31250)⟩, ⟨areaIndex (0,2,4),true,(542093/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(8623/50000)⟩, ⟨areaIndex (2,5,8),true,(117037/1000000)⟩, ⟨areaIndex (4,8,9),false,(489809/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(187453/1000000)⟩, ⟨areaIndex (3,4,8),false,(8467/25000)⟩, ⟨areaIndex (2,4,8),false,(7699/15625)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 35,[65, 12, 9],⟨areaIndex (1,4,5),true,(451461/1000000)⟩⟩, .regular ⟨.polynomial 67,[466, 15, 21],⟨areaIndex (1,4,9),true,(509019/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[14, 25, 444],⟨areaIndex (1,5,7),true,(94321/250000)⟩⟩, .regular ⟨.polynomial 77,[49, 10, 453],⟨areaIndex (2,3,5),true,(3689/8000)⟩⟩,
   .regular ⟨.polynomial 38,[458, 455, 10],⟨areaIndex (3,4,5),true,(17923/50000)⟩⟩, .regular ⟨.polynomial 39,[455, 24, 446],⟨areaIndex (3,5,9),true,(410937/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[451, 26, 55],⟨areaIndex (4,8,9),true,(36743/100000)⟩⟩, .regular ⟨.polynomial 3,[492, 466, 33, 8, 443],⟨areaIndex (1,2,5),true,(19951/62500)⟩⟩,
   .regular ⟨.polynomial 81,[34, 468, 485, 4, 402],⟨areaIndex (0,2,3),true,(274993/1000000)⟩⟩, .regular ⟨.polynomial 69,[35, 63, 486, 468, 445],⟨areaIndex (2,5,9),true,(2979/20000)⟩⟩,
   .regular ⟨.polynomial 40,[2, 470, 478, 6, 404],⟨areaIndex (1,2,3),true,(118581/500000)⟩⟩, .regular ⟨.polynomial 78,[494, 4, 483, 9, 442],⟨areaIndex (1,4,8),true,(117843/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(117843/1000000)⟩, ⟨areaIndex (1,2,3),true,(118581/500000)⟩, ⟨areaIndex (2,5,9),true,(2979/20000)⟩,
   ⟨areaIndex (0,2,3),true,(274993/1000000)⟩, ⟨areaIndex (1,2,5),true,(19951/62500)⟩, ⟨areaIndex (4,8,9),true,(36743/100000)⟩,
   ⟨areaIndex (3,5,9),true,(410937/1000000)⟩, ⟨areaIndex (3,4,5),true,(17923/50000)⟩, ⟨areaIndex (2,3,5),true,(3689/8000)⟩,
   ⟨areaIndex (1,5,7),true,(94321/250000)⟩, ⟨areaIndex (1,4,9),true,(509019/1000000)⟩, ⟨areaIndex (1,4,5),true,(451461/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 82,[48, 464, 66, 465, 20],⟨areaIndex (2,3,4),true,(153349/1000000)⟩⟩, .regular ⟨.polynomial 44,[471, 459, 67, 19, 37],⟨areaIndex (4,7,9),true,(106421/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[23, 0, 460, 459, 22],⟨areaIndex (4,5,7),true,(172497/1000000)⟩⟩, .regular ⟨.polynomial 46,[41, 461, 18, 5, 39],⟨areaIndex (0,5,9),true,(441073/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[20, 457, 0, 466, 47],⟨areaIndex (0,5,8),true,(168179/1000000)⟩⟩, .regular ⟨.polynomial 49,[17, 458, 70, 467, 48],⟨areaIndex (1,5,8),true,(7539/50000)⟩⟩,
   .regular ⟨.polynomial 50,[477, 459, 8, 27, 410],⟨areaIndex (2,5,8),true,(58759/500000)⟩⟩, .regular ⟨.polynomial 51,[14, 460, 469, 465, 50],⟨areaIndex (4,5,8),true,(187549/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[488, 14, 73, 480, 414],⟨areaIndex (1,3,9),true,(235961/1000000)⟩⟩, .regular ⟨.polynomial 54,[481, 467, 11, 473, 52],⟨areaIndex (2,4,9),true,(75107/500000)⟩⟩,
   .regular ⟨.polynomial 55,[21, 499, 468, 507, 20, 48, 458],⟨areaIndex (1,5,9),true,(378193/1000000)⟩⟩, .regular ⟨.polynomial 74,[471, 24, 46, 10, 51, 481, 34],⟨areaIndex (1,3,7),true,(179093/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(179093/1000000)⟩, ⟨areaIndex (1,5,9),true,(378193/1000000)⟩, ⟨areaIndex (2,4,9),true,(75107/500000)⟩,
   ⟨areaIndex (1,3,9),true,(235961/1000000)⟩, ⟨areaIndex (4,5,8),true,(187549/1000000)⟩, ⟨areaIndex (2,5,8),true,(58759/500000)⟩,
   ⟨areaIndex (1,5,8),true,(7539/50000)⟩, ⟨areaIndex (0,5,8),true,(168179/1000000)⟩, ⟨areaIndex (0,5,9),true,(441073/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(172497/1000000)⟩, ⟨areaIndex (4,7,9),true,(106421/1000000)⟩, ⟨areaIndex (2,3,4),true,(153349/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 56,[21, 2, 56, 25, 1, 482, 48],⟨areaIndex (1,7,9),true,(3891/12500)⟩⟩, .regular ⟨.polynomial 11,[483, 475, 470, 21, 61, 476, 55],⟨areaIndex (2,7,8),true,(178851/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[471, 20, 19, 477, 12, 476, 56],⟨areaIndex (7,8,9),true,(17331/100000)⟩⟩, .regular ⟨.polynomial 87,[30, 48, 11, 481, 29, 478, 419],⟨areaIndex (0,3,7),true,(188369/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[72, 469, 481, 12, 500, 22, 420],⟨areaIndex (0,3,8),true,(248771/1000000)⟩⟩, .regular ⟨.polynomial 61,[16, 470, 482, 19, 65, 23, 421],⟨areaIndex (2,3,8),true,(129209/500000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 503, 484],⟨areaIndex (0,3,4),true,(374369/1000000)⟩⟩, .regular ⟨.polynomial 75,[2, 14, 481],⟨areaIndex (0,3,5),true,(10199/20000)⟩⟩,
   .regular ⟨.polynomial 15,[504, 15, 12],⟨areaIndex (0,4,5),true,(56091/125000)⟩⟩, .regular ⟨.polynomial 72,[9, 498, 487],⟨areaIndex (1,3,4),true,(365093/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[62, 16, 484],⟨areaIndex (1,3,5),true,(482569/1000000)⟩⟩, .regular ⟨.polynomial 62,[500, 10, 21],⟨areaIndex (1,4,9),true,(510701/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(510701/1000000)⟩, ⟨areaIndex (1,3,5),true,(482569/1000000)⟩, ⟨areaIndex (1,3,4),true,(365093/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(56091/125000)⟩, ⟨areaIndex (0,3,5),true,(10199/20000)⟩, ⟨areaIndex (0,3,4),true,(374369/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(129209/500000)⟩, ⟨areaIndex (0,3,8),true,(248771/1000000)⟩, ⟨areaIndex (0,3,7),true,(188369/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(17331/100000)⟩, ⟨areaIndex (2,7,8),true,(178851/1000000)⟩, ⟨areaIndex (1,7,9),true,(3891/12500)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 63,[18, 59, 478],⟨areaIndex (1,5,7),true,(379181/1000000)⟩⟩, .regular ⟨.polynomial 18,[495, 11, 482],⟨areaIndex (2,4,8),true,(364851/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[19, 12, 480],⟨areaIndex (2,5,7),true,(389369/1000000)⟩⟩, .regular ⟨.polynomial 20,[493, 490, 24],⟨areaIndex (3,4,5),true,(358497/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[485, 26, 13],⟨areaIndex (4,8,9),true,(372731/1000000)⟩⟩, .regular ⟨.polynomial 23,[483, 482, 14],⟨areaIndex (5,7,9),true,(35931/100000)⟩⟩,
   .regular ⟨.polynomial 27,[2],⟨areaIndex (3,5,9),false,(521301/1000000)⟩⟩, .regular ⟨.polynomial 27,[37],⟨areaIndex (3,4,5),false,(468861/1000000)⟩⟩,
   .support 73 ⟨areaIndex (1,2,4), areaIndex (2,4,8), areaIndex (1,2,8), (1023/1000)⟩ [45, 55] ⟨areaIndex (1,2,8),true,(252343/1000000)⟩, .support 80 ⟨areaIndex (1,3,4), areaIndex (3,4,8), areaIndex (1,3,8), (1023/1000)⟩ [11, 55] ⟨areaIndex (1,3,8),true,(244223/1000000)⟩,
   .support 64 ⟨areaIndex (1,4,9), areaIndex (4,8,9), areaIndex (1,8,9), (1023/1000)⟩ [10, 54] ⟨areaIndex (1,8,9),true,(266179/1000000)⟩, .regular ⟨.polynomial 31,[14],⟨areaIndex (0,2,5),true,(56091/125000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(56091/125000)⟩, ⟨areaIndex (1,8,9),true,(266179/1000000)⟩, ⟨areaIndex (1,3,8),true,(244223/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(252343/1000000)⟩, ⟨areaIndex (3,4,5),false,(468861/1000000)⟩, ⟨areaIndex (3,5,9),false,(521301/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(35931/100000)⟩, ⟨areaIndex (4,8,9),true,(372731/1000000)⟩, ⟨areaIndex (3,4,5),true,(358497/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(389369/1000000)⟩, ⟨areaIndex (2,4,8),true,(364851/1000000)⟩, ⟨areaIndex (1,5,7),true,(379181/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 32,[8],⟨areaIndex (2,3,5),false,(641503/1000000)⟩⟩, .regular ⟨.polynomial 33,[36],⟨areaIndex (2,4,5),false,(846651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[482, 30, 33, 522, 66, 515, 13],⟨areaIndex (1,7,8),true,(136407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[2, 501, 32, 21, 536, 535, 533],⟨areaIndex (0,1,8),true,(10371/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[2, 37, 13, 510, 30, 498],⟨areaIndex (4,7,9),true,(26709/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[3, 33, 34, 15, 513, 505, 47],⟨areaIndex (3,8,9),true,(230009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[10, 39, 505, 508, 45, 59, 6],⟨areaIndex (0,2,7),true,(362433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,9, false⟩,[11, 40, 506, 509, 515, 33, 45],⟨areaIndex (2,7,9),true,(57723/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[66, 501, 504, 510, 540, 539, 4],⟨areaIndex (0,1,7),true,(130449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,2, false⟩,[67, 502, 505, 511, 46, 58, 12],⟨areaIndex (1,2,7),true,(309887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,1,9, false⟩,[68, 503, 506, 512, 37, 22, 11],⟨areaIndex (1,7,9),true,(319701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[16, 500, 5, 509, 27, 43],⟨areaIndex (0,5,8),true,(84831/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(84831/500000)⟩, ⟨areaIndex (1,7,9),true,(319701/1000000)⟩, ⟨areaIndex (1,2,7),true,(309887/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(130449/1000000)⟩, ⟨areaIndex (2,7,9),true,(57723/500000)⟩, ⟨areaIndex (0,2,7),true,(362433/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(230009/1000000)⟩, ⟨areaIndex (4,7,9),true,(26709/250000)⟩, ⟨areaIndex (0,1,8),true,(10371/100000)⟩,
   ⟨areaIndex (1,7,8),true,(136407/1000000)⟩, ⟨areaIndex (2,4,5),false,(846651/1000000)⟩, ⟨areaIndex (2,3,5),false,(641503/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[17, 501, 6, 510, 25, 37],⟨areaIndex (1,5,8),true,(153559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[18, 502, 7, 511, 48, 11, 39],⟨areaIndex (2,4,8),false,(490411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[19, 503, 8, 512, 18, 455],⟨areaIndex (3,4,8),false,(167359/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[20, 504, 9, 513, 23, 509],⟨areaIndex (4,5,8),true,(37553/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[21, 505, 10, 514, 516, 456],⟨areaIndex (4,8,9),false,(244739/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[457, 506, 24, 1, 70, 17, 542],⟨areaIndex (0,2,8),true,(157301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[458, 507, 25, 2, 525, 56],⟨areaIndex (2,5,8),true,(117577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,4,5, false⟩,[2, 40, 14, 512, 3, 513],⟨areaIndex (4,5,7),true,(172841/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[13, 541, 526],⟨areaIndex (0,2,4),true,(548433/1000000)⟩⟩, .regular ⟨.polynomial 66,[40, 9, 519],⟨areaIndex (0,3,5),true,(511433/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[542, 10, 6],⟨areaIndex (0,4,5),true,(450427/1000000)⟩⟩, .regular ⟨.polynomial 0,[13, 536, 529],⟨areaIndex (1,2,4),true,(495887/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(495887/1000000)⟩, ⟨areaIndex (0,4,5),true,(450427/1000000)⟩, ⟨areaIndex (0,3,5),true,(511433/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(548433/1000000)⟩, ⟨areaIndex (4,5,7),true,(172841/1000000)⟩, ⟨areaIndex (2,5,8),true,(117577/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(157301/500000)⟩, ⟨areaIndex (4,8,9),false,(244739/500000)⟩, ⟨areaIndex (4,5,8),true,(37553/200000)⟩,
   ⟨areaIndex (3,4,8),false,(167359/500000)⟩, ⟨areaIndex (2,4,8),false,(490411/1000000)⟩, ⟨areaIndex (1,5,8),true,(153559/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 76,[26, 11, 522],⟨areaIndex (1,3,5),true,(245391/500000)⟩⟩, .regular ⟨.polynomial 35,[61, 12, 9],⟨areaIndex (1,4,5),true,(459167/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[539, 15, 21],⟨areaIndex (1,4,9),true,(519537/1000000)⟩⟩, .regular ⟨.polynomial 36,[14, 24, 517],⟨areaIndex (1,5,7),true,(191483/500000)⟩⟩,
   .regular ⟨.polynomial 77,[46, 9, 526],⟨areaIndex (2,3,5),true,(93799/200000)⟩⟩, .regular ⟨.polynomial 37,[10, 51, 519],⟨areaIndex (2,5,7),true,(97357/250000)⟩⟩,
   .regular ⟨.polynomial 38,[532, 529, 10],⟨areaIndex (3,4,5),true,(358841/1000000)⟩⟩, .regular ⟨.polynomial 39,[529, 25, 520],⟨areaIndex (3,5,9),true,(416009/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[525, 27, 53],⟨areaIndex (4,8,9),true,(186573/500000)⟩⟩, .regular ⟨.polynomial 3,[566, 540, 33, 9, 517],⟨areaIndex (1,2,5),true,(326631/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[34, 542, 559, 5, 476],⟨areaIndex (0,2,3),true,(55783/200000)⟩⟩, .regular ⟨.polynomial 69,[35, 61, 560, 542, 519],⟨areaIndex (2,5,9),true,(30027/200000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(30027/200000)⟩, ⟨areaIndex (0,2,3),true,(55783/200000)⟩, ⟨areaIndex (1,2,5),true,(326631/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(186573/500000)⟩, ⟨areaIndex (3,5,9),true,(416009/1000000)⟩, ⟨areaIndex (3,4,5),true,(358841/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(97357/250000)⟩, ⟨areaIndex (2,3,5),true,(93799/200000)⟩, ⟨areaIndex (1,5,7),true,(191483/500000)⟩,
   ⟨areaIndex (1,4,9),true,(519537/1000000)⟩, ⟨areaIndex (1,4,5),true,(459167/1000000)⟩, ⟨areaIndex (1,3,5),true,(245391/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 40,[2, 544, 552, 7, 478],⟨areaIndex (1,2,3),true,(241807/1000000)⟩⟩, .regular ⟨.polynomial 78,[568, 4, 557, 10, 516],⟨areaIndex (1,4,8),true,(119951/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[48, 538, 64, 539, 21],⟨areaIndex (2,3,4),true,(77471/500000)⟩⟩, .regular ⟨.polynomial 44,[545, 533, 65, 19, 37],⟨areaIndex (4,7,9),true,(106897/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[24, 0, 534, 533, 23],⟨areaIndex (4,5,7),true,(2701/15625)⟩⟩, .regular ⟨.polynomial 46,[41, 535, 18, 5, 39],⟨areaIndex (0,5,9),true,(89539/200000)⟩⟩,
   .regular ⟨.polynomial 70,[20, 531, 0, 540, 47],⟨areaIndex (0,5,8),true,(42777/250000)⟩⟩, .regular ⟨.polynomial 49,[18, 532, 68, 541, 48],⟨areaIndex (1,5,8),true,(9689/62500)⟩⟩,
   .regular ⟨.polynomial 50,[551, 533, 8, 28, 484],⟨areaIndex (2,5,8),true,(5893/50000)⟩⟩, .regular ⟨.polynomial 51,[14, 534, 543, 539, 50],⟨areaIndex (4,5,8),true,(93913/500000)⟩⟩,
   .regular ⟨.polynomial 53,[562, 14, 71, 554, 488],⟨areaIndex (1,3,9),true,(1931/8000)⟩⟩, .regular ⟨.polynomial 54,[555, 541, 11, 547, 52],⟨areaIndex (2,4,9),true,(150593/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(150593/1000000)⟩, ⟨areaIndex (1,3,9),true,(1931/8000)⟩, ⟨areaIndex (4,5,8),true,(93913/500000)⟩,
   ⟨areaIndex (2,5,8),true,(5893/50000)⟩, ⟨areaIndex (1,5,8),true,(9689/62500)⟩, ⟨areaIndex (0,5,8),true,(42777/250000)⟩,
   ⟨areaIndex (0,5,9),true,(89539/200000)⟩, ⟨areaIndex (4,5,7),true,(2701/15625)⟩, ⟨areaIndex (4,7,9),true,(106897/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(77471/500000)⟩, ⟨areaIndex (1,4,8),true,(119951/1000000)⟩, ⟨areaIndex (1,2,3),true,(241807/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 55,[22, 573, 542, 581, 21, 48, 532],⟨areaIndex (1,5,9),true,(77459/200000)⟩⟩, .regular ⟨.polynomial 74,[545, 25, 46, 10, 51, 555, 35],⟨areaIndex (1,3,7),true,(22931/125000)⟩⟩,
   .regular ⟨.polynomial 56,[22, 2, 56, 26, 1, 556, 48],⟨areaIndex (1,7,9),true,(321109/1000000)⟩⟩, .regular ⟨.polynomial 57,[20, 43, 19, 557, 551, 21, 491],⟨areaIndex (2,3,7),true,(29571/200000)⟩⟩,
   .regular ⟨.polynomial 11,[558, 550, 545, 23, 62, 551, 56],⟨areaIndex (2,7,8),true,(91921/500000)⟩⟩, .regular ⟨.polynomial 12,[546, 21, 20, 552, 13, 551, 57],⟨areaIndex (7,8,9),true,(88867/500000)⟩⟩,
   .regular ⟨.polynomial 58,[33, 550, 574, 2, 36, 556, 40],⟨areaIndex (0,3,7),true,(95851/500000)⟩⟩, .regular ⟨.polynomial 88,[23, 561, 19, 557, 563, 14, 54],⟨areaIndex (4,7,9),true,(21427/200000)⟩⟩,
   .regular ⟨.polynomial 60,[73, 545, 557, 14, 576, 24, 496],⟨areaIndex (0,3,8),true,(15761/62500)⟩⟩, .regular ⟨.polynomial 61,[18, 546, 558, 21, 67, 25, 497],⟨areaIndex (2,3,8),true,(132231/500000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 579, 560],⟨areaIndex (0,3,4),true,(188851/500000)⟩⟩, .regular ⟨.polynomial 75,[2, 16, 557],⟨areaIndex (0,3,5),true,(129071/250000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(129071/250000)⟩, ⟨areaIndex (0,3,4),true,(188851/500000)⟩, ⟨areaIndex (2,3,8),true,(132231/500000)⟩,
   ⟨areaIndex (0,3,8),true,(15761/62500)⟩, ⟨areaIndex (4,7,9),true,(21427/200000)⟩, ⟨areaIndex (0,3,7),true,(95851/500000)⟩,
   ⟨areaIndex (7,8,9),true,(88867/500000)⟩, ⟨areaIndex (2,7,8),true,(91921/500000)⟩, ⟨areaIndex (2,3,7),true,(29571/200000)⟩,
   ⟨areaIndex (1,7,9),true,(321109/1000000)⟩, ⟨areaIndex (1,3,7),true,(22931/125000)⟩, ⟨areaIndex (1,5,9),true,(77459/200000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 15,[580, 17, 14],⟨areaIndex (0,4,5),true,(225967/500000)⟩⟩, .regular ⟨.polynomial 72,[11, 574, 563],⟨areaIndex (1,3,4),true,(46181/125000)⟩⟩,
   .regular ⟨.polynomial 79,[64, 18, 560],⟨areaIndex (1,3,5),true,(492247/1000000)⟩⟩, .regular ⟨.polynomial 62,[576, 12, 7],⟨areaIndex (1,4,9),true,(130311/250000)⟩⟩,
   .regular ⟨.polynomial 63,[20, 61, 554],⟨areaIndex (1,5,7),true,(384431/1000000)⟩⟩, .regular ⟨.polynomial 18,[571, 12, 558],⟨areaIndex (2,4,8),true,(184921/500000)⟩⟩,
   .regular ⟨.polynomial 19,[21, 13, 556],⟨areaIndex (2,5,7),true,(197351/500000)⟩⟩, .regular ⟨.polynomial 20,[569, 566, 26],⟨areaIndex (3,4,5),true,(22429/62500)⟩⟩,
   .regular ⟨.polynomial 22,[561, 12, 14],⟨areaIndex (4,8,9),true,(377869/1000000)⟩⟩, .regular ⟨.polynomial 23,[559, 558, 15],⟨areaIndex (5,7,9),true,(181867/500000)⟩⟩,
   .regular ⟨.polynomial 27,[2],⟨areaIndex (3,5,9),false,(260467/500000)⟩⟩, .regular ⟨.polynomial 27,[39],⟨areaIndex (3,4,5),false,(463789/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(463789/1000000)⟩, ⟨areaIndex (3,5,9),false,(260467/500000)⟩, ⟨areaIndex (5,7,9),true,(181867/500000)⟩,
   ⟨areaIndex (4,8,9),true,(377869/1000000)⟩, ⟨areaIndex (3,4,5),true,(22429/62500)⟩, ⟨areaIndex (2,5,7),true,(197351/500000)⟩,
   ⟨areaIndex (2,4,8),true,(184921/500000)⟩, ⟨areaIndex (1,5,7),true,(384431/1000000)⟩, ⟨areaIndex (1,4,9),true,(130311/250000)⟩,
   ⟨areaIndex (1,3,5),true,(492247/1000000)⟩, ⟨areaIndex (1,3,4),true,(46181/125000)⟩, ⟨areaIndex (0,4,5),true,(225967/500000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.support 73 ⟨areaIndex (1,2,4), areaIndex (2,4,8), areaIndex (1,2,8), (1023/1000)⟩ [48, 58] ⟨areaIndex (1,2,8),true,(129083/500000)⟩, .support 80 ⟨areaIndex (1,3,4), areaIndex (3,4,8), areaIndex (1,3,8), (1023/1000)⟩ [11, 58] ⟨areaIndex (1,3,8),true,(248567/1000000)⟩,
   .support 64 ⟨areaIndex (1,4,9), areaIndex (4,8,9), areaIndex (1,8,9), (1023/1000)⟩ [10, 57] ⟨areaIndex (1,8,9),true,(135921/500000)⟩, .regular ⟨.polynomial 31,[14],⟨areaIndex (0,2,5),true,(225967/500000)⟩⟩,
   .regular ⟨.polynomial 32,[8],⟨areaIndex (2,3,5),false,(40071/62500)⟩⟩, .regular ⟨.polynomial 33,[38],⟨areaIndex (2,4,5),false,(422529/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[558, 32, 35, 598, 69, 591, 13],⟨areaIndex (1,7,8),true,(137149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[2, 577, 34, 21, 612, 611, 609],⟨areaIndex (0,1,8),true,(103747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[2, 39, 13, 586, 32, 574],⟨areaIndex (4,7,9),true,(5359/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[3, 35, 36, 15, 589, 581, 49],⟨areaIndex (3,8,9),true,(46873/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[10, 41, 581, 584, 47, 61, 6],⟨areaIndex (0,2,7),true,(367653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,9, false⟩,[11, 42, 582, 585, 591, 35, 47],⟨areaIndex (2,7,9),true,(23201/200000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(23201/200000)⟩, ⟨areaIndex (0,2,7),true,(367653/1000000)⟩, ⟨areaIndex (3,8,9),true,(46873/200000)⟩,
   ⟨areaIndex (4,7,9),true,(5359/50000)⟩, ⟨areaIndex (0,1,8),true,(103747/1000000)⟩, ⟨areaIndex (1,7,8),true,(137149/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(422529/500000)⟩, ⟨areaIndex (2,3,5),false,(40071/62500)⟩, ⟨areaIndex (0,2,5),true,(225967/500000)⟩,
   ⟨areaIndex (1,8,9),true,(135921/500000)⟩, ⟨areaIndex (1,3,8),true,(248567/1000000)⟩, ⟨areaIndex (1,2,8),true,(129083/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[69, 577, 580, 586, 616, 615, 4],⟨areaIndex (0,1,7),true,(65391/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,2, false⟩,[70, 578, 581, 587, 48, 61, 12],⟨areaIndex (1,2,7),true,(316947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,1,9, false⟩,[71, 579, 582, 588, 39, 22, 11],⟨areaIndex (1,7,9),true,(819/2500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[16, 576, 5, 585, 27, 45],⟨areaIndex (0,5,8),true,(86047/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[17, 577, 6, 586, 25, 39],⟨areaIndex (1,5,8),true,(7851/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[18, 578, 7, 587, 50, 11, 41],⟨areaIndex (2,4,8),false,(30549/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[19, 579, 8, 588, 18, 531],⟨areaIndex (3,4,8),false,(331363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[20, 580, 9, 589, 23, 585],⟨areaIndex (4,5,8),true,(187963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[21, 581, 10, 590, 592, 532],⟨areaIndex (4,8,9),false,(489269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[533, 582, 24, 1, 72, 17, 618],⟨areaIndex (0,2,8),true,(159607/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[534, 583, 25, 2, 601, 58],⟨areaIndex (2,5,8),true,(117897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,4,5, false⟩,[2, 41, 14, 588, 3, 589],⟨areaIndex (4,5,7),true,(17309/100000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(17309/100000)⟩, ⟨areaIndex (2,5,8),true,(117897/1000000)⟩, ⟨areaIndex (0,2,8),true,(159607/500000)⟩,
   ⟨areaIndex (4,8,9),false,(489269/1000000)⟩, ⟨areaIndex (4,5,8),true,(187963/1000000)⟩, ⟨areaIndex (3,4,8),false,(331363/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(30549/62500)⟩, ⟨areaIndex (1,5,8),true,(7851/50000)⟩, ⟨areaIndex (0,5,8),true,(86047/500000)⟩,
   ⟨areaIndex (1,7,9),true,(819/2500)⟩, ⟨areaIndex (1,2,7),true,(316947/1000000)⟩, ⟨areaIndex (0,1,7),true,(65391/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 65,[13, 617, 602],⟨areaIndex (0,2,4),true,(553653/1000000)⟩⟩, .regular ⟨.polynomial 66,[40, 9, 595],⟨areaIndex (0,3,5),true,(51727/100000)⟩⟩,
   .regular ⟨.polynomial 34,[618, 10, 6],⟨areaIndex (0,4,5),true,(453057/1000000)⟩⟩, .regular ⟨.polynomial 0,[13, 612, 605],⟨areaIndex (1,2,4),true,(502947/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[26, 11, 598],⟨areaIndex (1,3,5),true,(498587/1000000)⟩⟩, .regular ⟨.polynomial 35,[63, 12, 9],⟨areaIndex (1,4,5),true,(232467/500000)⟩⟩,
   .regular ⟨.polynomial 67,[615, 15, 21],⟨areaIndex (1,4,9),true,(26389/50000)⟩⟩, .regular ⟨.polynomial 36,[14, 24, 593],⟨areaIndex (1,5,7),true,(387169/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[46, 9, 602],⟨areaIndex (2,3,5),true,(475359/1000000)⟩⟩, .regular ⟨.polynomial 37,[10, 52, 595],⟨areaIndex (2,5,7),true,(394739/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[608, 605, 10],⟨areaIndex (3,4,5),true,(35909/100000)⟩⟩, .regular ⟨.polynomial 39,[605, 25, 596],⟨areaIndex (3,5,9),true,(84073/200000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(84073/200000)⟩, ⟨areaIndex (3,4,5),true,(35909/100000)⟩, ⟨areaIndex (2,5,7),true,(394739/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(475359/1000000)⟩, ⟨areaIndex (1,5,7),true,(387169/1000000)⟩, ⟨areaIndex (1,4,9),true,(26389/50000)⟩,
   ⟨areaIndex (1,4,5),true,(232467/500000)⟩, ⟨areaIndex (1,3,5),true,(498587/1000000)⟩, ⟨areaIndex (1,2,4),true,(502947/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(453057/1000000)⟩, ⟨areaIndex (0,3,5),true,(51727/100000)⟩, ⟨areaIndex (0,2,4),true,(553653/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 68,[601, 27, 54],⟨areaIndex (4,8,9),true,(188957/500000)⟩⟩, .regular ⟨.polynomial 3,[642, 616, 33, 9, 593],⟨areaIndex (1,2,5),true,(33207/100000)⟩⟩,
   .regular ⟨.polynomial 81,[34, 618, 635, 5, 552],⟨areaIndex (0,2,3),true,(8807/31250)⟩⟩, .regular ⟨.polynomial 69,[35, 63, 636, 618, 595],⟨areaIndex (2,5,9),true,(75439/500000)⟩⟩,
   .regular ⟨.polynomial 40,[2, 620, 628, 7, 554],⟨areaIndex (1,2,3),true,(49079/200000)⟩⟩, .regular ⟨.polynomial 78,[644, 4, 633, 10, 592],⟨areaIndex (1,4,8),true,(121653/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[48, 614, 66, 615, 21],⟨areaIndex (2,3,4),true,(156173/1000000)⟩⟩, .regular ⟨.polynomial 44,[621, 609, 67, 19, 37],⟨areaIndex (4,7,9),true,(107221/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[24, 0, 610, 609, 23],⟨areaIndex (4,5,7),true,(86553/500000)⟩⟩, .regular ⟨.polynomial 46,[41, 611, 18, 5, 39],⟨areaIndex (0,5,9),true,(226019/500000)⟩⟩,
   .regular ⟨.polynomial 70,[20, 607, 0, 616, 47],⟨areaIndex (0,5,8),true,(86523/500000)⟩⟩, .regular ⟨.polynomial 49,[18, 608, 70, 617, 48],⟨areaIndex (1,5,8),true,(19769/125000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(19769/125000)⟩, ⟨areaIndex (0,5,8),true,(86523/500000)⟩, ⟨areaIndex (0,5,9),true,(226019/500000)⟩,
   ⟨areaIndex (4,5,7),true,(86553/500000)⟩, ⟨areaIndex (4,7,9),true,(107221/1000000)⟩, ⟨areaIndex (2,3,4),true,(156173/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(121653/1000000)⟩, ⟨areaIndex (1,2,3),true,(49079/200000)⟩, ⟨areaIndex (2,5,9),true,(75439/500000)⟩,
   ⟨areaIndex (0,2,3),true,(8807/31250)⟩, ⟨areaIndex (1,2,5),true,(33207/100000)⟩, ⟨areaIndex (4,8,9),true,(188957/500000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 50,[627, 609, 8, 28, 560],⟨areaIndex (2,5,8),true,(4723/40000)⟩⟩, .regular ⟨.polynomial 51,[14, 610, 619, 615, 50],⟨areaIndex (4,5,8),true,(188003/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[647, 14, 4, 630, 564],⟨areaIndex (0,3,9),true,(132571/500000)⟩⟩, .regular ⟨.polynomial 53,[639, 15, 74, 631, 565],⟨areaIndex (1,3,9),true,(49093/200000)⟩⟩,
   .regular ⟨.polynomial 54,[632, 618, 12, 624, 53],⟨areaIndex (2,4,9),true,(9427/62500)⟩⟩, .regular ⟨.polynomial 55,[23, 650, 619, 658, 22, 49, 609],⟨areaIndex (1,5,9),true,(394039/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[622, 26, 47, 11, 52, 632, 36],⟨areaIndex (1,3,7),true,(18681/100000)⟩⟩, .regular ⟨.polynomial 56,[23, 2, 57, 27, 1, 633, 49],⟨areaIndex (1,7,9),true,(6579/20000)⟩⟩,
   .regular ⟨.polynomial 57,[21, 44, 20, 634, 628, 22, 568],⟨areaIndex (2,3,7),true,(149289/1000000)⟩⟩, .regular ⟨.polynomial 11,[635, 627, 622, 24, 63, 628, 57],⟨areaIndex (2,7,8),true,(18813/100000)⟩⟩,
   .regular ⟨.polynomial 12,[623, 22, 21, 629, 14, 628, 58],⟨areaIndex (7,8,9),true,(45393/250000)⟩⟩, .regular ⟨.polynomial 58,[34, 627, 651, 2, 37, 633, 41],⟨areaIndex (0,3,7),true,(194483/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(194483/1000000)⟩, ⟨areaIndex (7,8,9),true,(45393/250000)⟩, ⟨areaIndex (2,7,8),true,(18813/100000)⟩,
   ⟨areaIndex (2,3,7),true,(149289/1000000)⟩, ⟨areaIndex (1,7,9),true,(6579/20000)⟩, ⟨areaIndex (1,3,7),true,(18681/100000)⟩,
   ⟨areaIndex (1,5,9),true,(394039/1000000)⟩, ⟨areaIndex (2,4,9),true,(9427/62500)⟩, ⟨areaIndex (1,3,9),true,(49093/200000)⟩,
   ⟨areaIndex (0,3,9),true,(132571/500000)⟩, ⟨areaIndex (4,5,8),true,(188003/1000000)⟩, ⟨areaIndex (2,5,8),true,(4723/40000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 88,[24, 638, 20, 634, 640, 15, 55],⟨areaIndex (4,7,9),true,(107971/1000000)⟩⟩, .regular ⟨.polynomial 60,[74, 622, 634, 15, 653, 25, 573],⟨areaIndex (0,3,8),true,(2037/8000)⟩⟩,
   .regular ⟨.polynomial 61,[19, 623, 635, 22, 68, 26, 574],⟨areaIndex (2,3,8),true,(269557/1000000)⟩⟩, .regular ⟨.polynomial 84,[38, 65, 36, 51, 59, 2, 57],⟨areaIndex (0,7,9),true,(358241/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 657, 638],⟨areaIndex (0,3,4),true,(380483/1000000)⟩⟩, .regular ⟨.polynomial 75,[3, 18, 635],⟨areaIndex (0,3,5),true,(520671/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[658, 19, 16],⟨areaIndex (0,4,5),true,(454049/1000000)⟩⟩, .regular ⟨.polynomial 85,[660, 3, 6],⟨areaIndex (0,4,9),true,(139803/250000)⟩⟩,
   .regular ⟨.polynomial 72,[13, 653, 642],⟨areaIndex (1,3,4),true,(37281/100000)⟩⟩, .regular ⟨.polynomial 79,[67, 21, 639],⟨areaIndex (1,3,5),true,(499719/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[655, 14, 9],⟨areaIndex (1,4,9),true,(529921/1000000)⟩⟩, .regular ⟨.polynomial 63,[23, 64, 633],⟨areaIndex (1,5,7),true,(388301/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(388301/1000000)⟩, ⟨areaIndex (1,4,9),true,(529921/1000000)⟩, ⟨areaIndex (1,3,5),true,(499719/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(37281/100000)⟩, ⟨areaIndex (0,4,9),true,(139803/250000)⟩, ⟨areaIndex (0,4,5),true,(454049/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(520671/1000000)⟩, ⟨areaIndex (0,3,4),true,(380483/1000000)⟩, ⟨areaIndex (0,7,9),true,(358241/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(269557/1000000)⟩, ⟨areaIndex (0,3,8),true,(2037/8000)⟩, ⟨areaIndex (4,7,9),true,(107971/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 18,[650, 14, 637],⟨areaIndex (2,4,8),true,(37413/100000)⟩⟩, .regular ⟨.polynomial 20,[647, 644, 28],⟨areaIndex (3,4,5),true,(179553/500000)⟩⟩,
   .regular ⟨.polynomial 22,[639, 13, 15],⟨areaIndex (4,8,9),true,(382543/1000000)⟩⟩, .regular ⟨.polynomial 23,[637, 636, 16],⟨areaIndex (5,7,9),true,(91893/250000)⟩⟩,
   .regular ⟨.polynomial 89,[7],⟨areaIndex (0,1,4),false,(62719/100000)⟩⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (3,5,9),false,(130173/250000)⟩⟩,
   .regular ⟨.polynomial 27,[42],⟨areaIndex (3,4,5),false,(459433/1000000)⟩⟩, .support 73 ⟨areaIndex (1,2,4), areaIndex (2,4,8), areaIndex (1,2,8), (1023/1000)⟩ [51, 61] ⟨areaIndex (1,2,8),true,(262641/1000000)⟩,
   .support 80 ⟨areaIndex (1,3,4), areaIndex (3,4,8), areaIndex (1,3,8), (1023/1000)⟩ [11, 61] ⟨areaIndex (1,3,8),true,(252051/1000000)⟩, .support 64 ⟨areaIndex (1,4,9), areaIndex (4,8,9), areaIndex (1,8,9), (1023/1000)⟩ [10, 60] ⟨areaIndex (1,8,9),true,(69119/250000)⟩,
   .regular ⟨.polynomial 31,[15],⟨areaIndex (0,2,5),true,(454049/1000000)⟩⟩, .regular ⟨.polynomial 32,[9],⟨areaIndex (2,3,5),false,(320447/500000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(320447/500000)⟩, ⟨areaIndex (0,2,5),true,(454049/1000000)⟩, ⟨areaIndex (1,8,9),true,(69119/250000)⟩,
   ⟨areaIndex (1,3,8),true,(252051/1000000)⟩, ⟨areaIndex (1,2,8),true,(262641/1000000)⟩, ⟨areaIndex (3,4,5),false,(459433/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(130173/250000)⟩, ⟨areaIndex (0,1,4),false,(62719/100000)⟩, ⟨areaIndex (5,7,9),true,(91893/250000)⟩,
   ⟨areaIndex (4,8,9),true,(382543/1000000)⟩, ⟨areaIndex (3,4,5),true,(179553/500000)⟩, ⟨areaIndex (2,4,8),true,(37413/100000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 33,[41],⟨areaIndex (2,4,5),false,(843827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[637, 35, 38, 677, 72, 670, 13],⟨areaIndex (1,7,8),true,(17213/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[638, 36, 39, 678, 683, 33, 46],⟨areaIndex (2,8,9),true,(14113/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,1, true⟩,[636, 665, 672, 73, 647, 10],⟨areaIndex (0,1,7),false,(534861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[637, 666, 673, 74, 80, 66, 680],⟨areaIndex (0,7,8),true,(121503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[5, 659, 40, 26, 694, 693, 691],⟨areaIndex (0,1,8),true,(103771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[5, 40, 41, 17, 670, 662, 54],⟨areaIndex (3,8,9),true,(3721/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[12, 46, 662, 665, 52, 66, 8],⟨areaIndex (0,2,7),true,(37171/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,5, false⟩,[13, 47, 663, 666, 645, 644],⟨areaIndex (0,5,7),false,(680133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,9, false⟩,[14, 48, 664, 667, 673, 40, 53],⟨areaIndex (2,7,9),true,(58211/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,4,5, true⟩,[15, 49, 665, 668, 15],⟨areaIndex (4,5,7),false,(273433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[76, 660, 663, 669, 699, 698, 5],⟨areaIndex (0,1,7),true,(65533/500000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(65533/500000)⟩, ⟨areaIndex (4,5,7),false,(273433/1000000)⟩, ⟨areaIndex (2,7,9),true,(58211/500000)⟩,
   ⟨areaIndex (0,5,7),false,(680133/1000000)⟩, ⟨areaIndex (0,2,7),true,(37171/100000)⟩, ⟨areaIndex (3,8,9),true,(3721/15625)⟩,
   ⟨areaIndex (0,1,8),true,(103771/1000000)⟩, ⟨areaIndex (0,7,8),true,(121503/1000000)⟩, ⟨areaIndex (0,1,7),false,(534861/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(14113/125000)⟩, ⟨areaIndex (1,7,8),true,(17213/125000)⟩, ⟨areaIndex (2,4,5),false,(843827/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,1,2, false⟩,[77, 661, 664, 670, 55, 68, 16],⟨areaIndex (1,2,7),true,(322519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,9, false⟩,[78, 662, 665, 671, 45, 26, 15],⟨areaIndex (1,7,9),true,(334003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,3, true⟩,[20, 659, 7, 668, 651, 47],⟨areaIndex (0,3,8),false,(129541/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,4, true⟩,[21, 660, 8, 669, 34, 651, 31],⟨areaIndex (0,4,8),false,(82293/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[22, 661, 9, 670, 34, 54],⟨areaIndex (0,5,8),true,(86867/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[23, 662, 10, 671, 647, 49],⟨areaIndex (1,3,8),false,(295639/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,4, true⟩,[24, 663, 11, 672, 33, 647, 31],⟨areaIndex (1,4,8),false,(100919/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[25, 664, 12, 673, 33, 49],⟨areaIndex (1,5,8),true,(9977/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[26, 665, 13, 674, 20, 684],⟨areaIndex (2,3,8),false,(197673/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[27, 666, 14, 675, 62, 20, 52],⟨areaIndex (2,4,8),false,(97513/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[28, 667, 15, 676, 27, 619],⟨areaIndex (3,4,8),false,(328501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[29, 668, 16, 677, 29],⟨areaIndex (3,8,9),false,(83673/250000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(83673/250000)⟩, ⟨areaIndex (3,4,8),false,(328501/1000000)⟩, ⟨areaIndex (2,4,8),false,(97513/200000)⟩,
   ⟨areaIndex (2,3,8),false,(197673/500000)⟩, ⟨areaIndex (1,5,8),true,(9977/62500)⟩, ⟨areaIndex (1,4,8),false,(100919/250000)⟩,
   ⟨areaIndex (1,3,8),false,(295639/500000)⟩, ⟨areaIndex (0,5,8),true,(86867/500000)⟩, ⟨areaIndex (0,4,8),false,(82293/250000)⟩,
   ⟨areaIndex (0,3,8),false,(129541/250000)⟩, ⟨areaIndex (1,7,9),true,(334003/1000000)⟩, ⟨areaIndex (1,2,7),true,(322519/1000000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[30, 669, 17, 678, 34, 674],⟨areaIndex (4,5,8),true,(188093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[31, 670, 18, 679, 681, 621],⟨areaIndex (4,8,9),false,(48913/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,5,9, true⟩,[32, 671, 19, 680, 32],⟨areaIndex (5,8,9),false,(47387/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[623, 672, 36, 2, 86, 28, 708],⟨areaIndex (0,2,8),true,(20187/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[624, 673, 37, 3, 691, 72],⟨areaIndex (2,5,8),true,(1181/10000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,4,5, false⟩,[3, 54, 52, 678, 4, 679],⟨areaIndex (4,5,7),true,(5421/31250)⟩⟩,
   .regular ⟨.polynomial 65,[22, 707, 692],⟨areaIndex (0,2,4),true,(55771/100000)⟩⟩, .regular ⟨.polynomial 66,[53, 14, 685],⟨areaIndex (0,3,5),true,(521359/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[708, 15, 7],⟨areaIndex (0,4,5),true,(454827/1000000)⟩⟩, .regular ⟨.polynomial 0,[20, 702, 695],⟨areaIndex (1,2,4),true,(508519/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[37, 14, 688],⟨areaIndex (1,3,5),true,(504683/1000000)⟩⟩, .regular ⟨.polynomial 35,[77, 15, 10],⟨areaIndex (1,4,5),true,(234689/500000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(234689/500000)⟩, ⟨areaIndex (1,3,5),true,(504683/1000000)⟩, ⟨areaIndex (1,2,4),true,(508519/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(454827/1000000)⟩, ⟨areaIndex (0,3,5),true,(521359/1000000)⟩, ⟨areaIndex (0,2,4),true,(55771/100000)⟩,
   ⟨areaIndex (4,5,7),true,(5421/31250)⟩, ⟨areaIndex (2,5,8),true,(1181/10000)⟩, ⟨areaIndex (0,2,8),true,(20187/62500)⟩,
   ⟨areaIndex (5,8,9),false,(47387/250000)⟩, ⟨areaIndex (4,8,9),false,(48913/100000)⟩, ⟨areaIndex (4,5,8),true,(188093/1000000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 67,[705, 22, 59],⟨areaIndex (1,4,9),true,(267487/500000)⟩⟩, .regular ⟨.polynomial 36,[17, 35, 683],⟨areaIndex (1,5,7),true,(6099/15625)⟩⟩,
   .regular ⟨.polynomial 77,[59, 9, 692],⟨areaIndex (2,3,5),true,(480657/1000000)⟩⟩, .regular ⟨.polynomial 90,[17, 701, 688],⟨areaIndex (2,7,8),false,(60313/200000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 66, 686],⟨areaIndex (2,5,7),true,(39923/100000)⟩⟩, .regular ⟨.polynomial 38,[699, 696, 11],⟨areaIndex (3,4,5),true,(22467/62500)⟩⟩,
   .regular ⟨.polynomial 91,[19, 694, 691],⟨areaIndex (3,4,7),false,(142501/1000000)⟩⟩, .regular ⟨.polynomial 91,[20, 701, 692],⟨areaIndex (3,7,8),false,(142501/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[698, 37, 689],⟨areaIndex (3,5,9),true,(26509/62500)⟩⟩, .regular ⟨.polynomial 3,[734, 708, 46, 11, 685],⟨areaIndex (1,2,5),true,(336159/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[47, 710, 727, 7, 644],⟨areaIndex (0,2,3),true,(284077/1000000)⟩⟩, .regular ⟨.polynomial 69,[48, 78, 728, 710, 687],⟨areaIndex (2,5,9),true,(37841/250000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(37841/250000)⟩, ⟨areaIndex (0,2,3),true,(284077/1000000)⟩, ⟨areaIndex (1,2,5),true,(336159/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(26509/62500)⟩, ⟨areaIndex (3,7,8),false,(142501/1000000)⟩, ⟨areaIndex (3,4,7),false,(142501/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(22467/62500)⟩, ⟨areaIndex (2,5,7),true,(39923/100000)⟩, ⟨areaIndex (2,7,8),false,(60313/200000)⟩,
   ⟨areaIndex (2,3,5),true,(480657/1000000)⟩, ⟨areaIndex (1,5,7),true,(6099/15625)⟩, ⟨areaIndex (1,4,9),true,(267487/500000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 69,[688, 646, 49, 79, 711],⟨areaIndex (0,2,9),false,(36103/125000)⟩⟩, .regular ⟨.polynomial 40,[3, 713, 721, 10, 647],⟨areaIndex (1,2,3),true,(31031/125000)⟩⟩,
   .regular ⟨.polynomial 4,[683, 648, 4, 81, 713],⟨areaIndex (1,2,9),false,(133919/500000)⟩⟩, .regular ⟨.polynomial 78,[738, 60, 727, 14, 686],⟨areaIndex (1,4,8),true,(6161/50000)⟩⟩,
   .regular ⟨.polynomial 92,[687, 41, 19, 75, 702],⟨areaIndex (0,4,7),false,(275877/1000000)⟩⟩, .regular ⟨.polynomial 6,[686, 42, 17, 715, 716],⟨areaIndex (1,4,7),false,(120859/500000)⟩⟩,
   .regular ⟨.polynomial 82,[65, 710, 85, 711, 28],⟨areaIndex (2,3,4),true,(157169/1000000)⟩⟩, .regular ⟨.polynomial 46,[56, 705, 22, 7, 54],⟨areaIndex (0,5,9),true,(91003/200000)⟩⟩,
   .regular ⟨.polynomial 70,[24, 701, 0, 710, 62],⟨areaIndex (0,5,8),true,(43597/250000)⟩⟩, .regular ⟨.polynomial 49,[22, 702, 87, 711, 63],⟨areaIndex (1,5,8),true,(160519/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[721, 703, 10, 33, 654],⟨areaIndex (2,5,8),true,(14777/125000)⟩⟩, .regular ⟨.polynomial 51,[17, 704, 713, 709, 65],⟨areaIndex (4,5,8),true,(188159/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(188159/1000000)⟩, ⟨areaIndex (2,5,8),true,(14777/125000)⟩, ⟨areaIndex (1,5,8),true,(160519/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(43597/250000)⟩, ⟨areaIndex (0,5,9),true,(91003/200000)⟩, ⟨areaIndex (2,3,4),true,(157169/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(120859/500000)⟩, ⟨areaIndex (0,4,7),false,(275877/1000000)⟩, ⟨areaIndex (1,4,8),true,(6161/50000)⟩,
   ⟨areaIndex (1,2,9),false,(133919/500000)⟩, ⟨areaIndex (1,2,3),true,(31031/125000)⟩, ⟨areaIndex (0,2,9),false,(36103/125000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 83,[741, 15, 4, 724, 658],⟨areaIndex (0,3,9),true,(53439/200000)⟩⟩, .regular ⟨.polynomial 52,[742, 711, 5, 92, 696],⟨areaIndex (2,5,9),true,(151367/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[697, 68, 6, 718, 712],⟨areaIndex (0,3,9),false,(599119/1000000)⟩⟩, .regular ⟨.polynomial 53,[735, 18, 93, 727, 661],⟨areaIndex (1,3,9),true,(248663/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[692, 70, 94, 720, 714],⟨areaIndex (1,3,9),false,(58243/100000)⟩⟩, .regular ⟨.polynomial 54,[729, 715, 3, 721, 71],⟨areaIndex (2,4,9),true,(150989/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[665, 72, 4, 722, 716],⟨areaIndex (2,3,9),false,(209301/1000000)⟩⟩, .regular ⟨.polynomial 55,[31, 748, 717, 756, 30, 68, 707],⟨areaIndex (1,5,9),true,(49937/125000)⟩⟩,
   .regular ⟨.polynomial 74,[720, 34, 66, 13, 71, 730, 46],⟨areaIndex (1,3,7),true,(189463/1000000)⟩⟩, .regular ⟨.polynomial 56,[31, 3, 77, 35, 1, 731, 68],⟨areaIndex (1,7,9),true,(41923/125000)⟩⟩,
   .regular ⟨.polynomial 57,[28, 60, 25, 732, 726, 29, 666],⟨areaIndex (2,3,7),true,(75257/500000)⟩⟩, .regular ⟨.polynomial 11,[733, 725, 720, 32, 82, 726, 76],⟨areaIndex (2,7,8),true,(95927/500000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(95927/500000)⟩, ⟨areaIndex (2,3,7),true,(75257/500000)⟩, ⟨areaIndex (1,7,9),true,(41923/125000)⟩,
   ⟨areaIndex (1,3,7),true,(189463/1000000)⟩, ⟨areaIndex (1,5,9),true,(49937/125000)⟩, ⟨areaIndex (2,3,9),false,(209301/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(150989/1000000)⟩, ⟨areaIndex (1,3,9),false,(58243/100000)⟩, ⟨areaIndex (1,3,9),true,(248663/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(599119/1000000)⟩, ⟨areaIndex (2,5,9),true,(151367/1000000)⟩, ⟨areaIndex (0,3,9),true,(53439/200000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 12,[721, 27, 81, 727, 95, 726, 77],⟨areaIndex (7,8,9),true,(46287/250000)⟩⟩, .regular ⟨.polynomial 58,[42, 725, 749, 2, 45, 731, 51],⟨areaIndex (0,3,7),true,(98349/500000)⟩⟩,
   .regular ⟨.polynomial 88,[29, 736, 12, 732, 738, 44, 74],⟨areaIndex (4,7,9),true,(27171/250000)⟩⟩, .regular ⟨.polynomial 95,[729, 0, 720, 733, 30, 724, 51],⟨areaIndex (4,5,7),true,(173897/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[76, 711, 44, 10, 77, 732, 726],⟨areaIndex (0,2,3),false,(319101/500000)⟩⟩, .regular ⟨.polynomial 97,[77, 705, 42, 11, 31, 733, 727],⟨areaIndex (1,2,3),false,(62703/100000)⟩⟩,
   .regular ⟨.polynomial 60,[97, 723, 735, 22, 754, 33, 674],⟨areaIndex (0,3,8),true,(32057/125000)⟩⟩, .regular ⟨.polynomial 98,[94, 724, 736, 11, 27, 34, 675],⟨areaIndex (1,3,8),true,(252153/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[25, 725, 737, 18, 91, 35, 676],⟨areaIndex (2,3,8),true,(273937/1000000)⟩⟩, .regular ⟨.polynomial 84,[50, 89, 48, 71, 82, 6, 80],⟨areaIndex (0,7,9),true,(91043/250000)⟩⟩,
   .regular ⟨.polynomial 99,[51, 727, 49, 79, 83, 91, 81],⟨areaIndex (0,8,9),true,(164081/500000)⟩⟩, .regular ⟨.polynomial 14,[9, 760, 741],⟨areaIndex (0,3,4),true,(191349/500000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(191349/500000)⟩, ⟨areaIndex (0,8,9),true,(164081/500000)⟩, ⟨areaIndex (0,7,9),true,(91043/250000)⟩,
   ⟨areaIndex (2,3,8),true,(273937/1000000)⟩, ⟨areaIndex (1,3,8),true,(252153/1000000)⟩, ⟨areaIndex (0,3,8),true,(32057/125000)⟩,
   ⟨areaIndex (1,2,3),false,(62703/100000)⟩, ⟨areaIndex (0,2,3),false,(319101/500000)⟩, ⟨areaIndex (4,5,7),true,(173897/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(27171/250000)⟩, ⟨areaIndex (0,3,7),true,(98349/500000)⟩, ⟨areaIndex (7,8,9),true,(46287/250000)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.polynomial 75,[5, 27, 738],⟨areaIndex (0,3,5),true,(130961/250000)⟩⟩, .regular ⟨.polynomial 15,[761, 28, 25],⟨areaIndex (0,4,5),true,(455547/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[763, 4, 11],⟨areaIndex (0,4,9),true,(17683/31250)⟩⟩, .regular ⟨.polynomial 100,[30, 82, 733],⟨areaIndex (0,5,7),true,(388891/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[19, 757, 746],⟨areaIndex (1,3,4),true,(375463/1000000)⟩⟩, .regular ⟨.polynomial 79,[9, 31, 743],⟨areaIndex (1,3,5),true,(63209/125000)⟩⟩,
   .regular ⟨.polynomial 17,[38, 32, 30],⟨areaIndex (1,4,5),true,(235949/500000)⟩⟩, .regular ⟨.polynomial 62,[760, 21, 16],⟨areaIndex (1,4,9),true,(134267/250000)⟩⟩,
   .regular ⟨.polynomial 63,[34, 90, 738],⟨areaIndex (1,5,7),true,(391223/1000000)⟩⟩, .regular ⟨.polynomial 101,[12, 34, 747],⟨areaIndex (2,3,5),true,(485153/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[756, 22, 743],⟨areaIndex (2,4,8),true,(188927/500000)⟩⟩, .regular ⟨.polynomial 19,[36, 23, 741],⟨areaIndex (2,5,7),true,(40307/100000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(40307/100000)⟩, ⟨areaIndex (2,4,8),true,(188927/500000)⟩, ⟨areaIndex (2,3,5),true,(485153/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(391223/1000000)⟩, ⟨areaIndex (1,4,9),true,(134267/250000)⟩, ⟨areaIndex (1,4,5),true,(235949/500000)⟩,
   ⟨areaIndex (1,3,5),true,(63209/125000)⟩, ⟨areaIndex (1,3,4),true,(375463/1000000)⟩, ⟨areaIndex (0,5,7),true,(388891/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(17683/31250)⟩, ⟨areaIndex (0,4,5),true,(455547/1000000)⟩, ⟨areaIndex (0,3,5),true,(130961/250000)⟩] ++ state58

theorem steps59_checked : replay facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.polynomial 20,[754, 751, 20],⟨areaIndex (3,4,5),true,(359897/1000000)⟩⟩, .regular ⟨.polynomial 22,[746, 22, 24],⟨areaIndex (4,8,9),true,(24177/62500)⟩⟩,
   .regular ⟨.polynomial 23,[744, 743, 25],⟨areaIndex (5,7,9),true,(92787/250000)⟩⟩, .regular ⟨.polynomial 102,[15],⟨areaIndex (0,1,3),false,(308651/500000)⟩⟩,
   .regular ⟨.polynomial 89,[11],⟨areaIndex (0,1,4),false,(624537/1000000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (3,5,9),false,(519901/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[57],⟨areaIndex (3,4,5),false,(227827/500000)⟩⟩, .support 73 ⟨areaIndex (1,2,4), areaIndex (2,4,8), areaIndex (1,2,8), (1023/1000)⟩ [69, 81] ⟨areaIndex (1,2,8),true,(266157/1000000)⟩,
   .support 80 ⟨areaIndex (1,3,4), areaIndex (3,4,8), areaIndex (1,3,8), (1023/1000)⟩ [15, 81] ⟨areaIndex (1,3,8),true,(15931/62500)⟩, .support 64 ⟨areaIndex (1,4,9), areaIndex (4,8,9), areaIndex (1,8,9), (1023/1000)⟩ [13, 79] ⟨areaIndex (1,8,9),true,(140139/500000)⟩,
   .regular ⟨.polynomial 31,[20],⟨areaIndex (0,2,5),true,(455547/1000000)⟩⟩, .regular ⟨.polynomial 32,[10],⟨areaIndex (2,3,5),false,(640103/1000000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(640103/1000000)⟩, ⟨areaIndex (0,2,5),true,(455547/1000000)⟩, ⟨areaIndex (1,8,9),true,(140139/500000)⟩,
   ⟨areaIndex (1,3,8),true,(15931/62500)⟩, ⟨areaIndex (1,2,8),true,(266157/1000000)⟩, ⟨areaIndex (3,4,5),false,(227827/500000)⟩,
   ⟨areaIndex (3,5,9),false,(519901/1000000)⟩, ⟨areaIndex (0,1,4),false,(624537/1000000)⟩, ⟨areaIndex (0,1,3),false,(308651/500000)⟩,
   ⟨areaIndex (5,7,9),true,(92787/250000)⟩, ⟨areaIndex (4,8,9),true,(24177/62500)⟩, ⟨areaIndex (3,4,5),true,(359897/1000000)⟩] ++ state59

theorem steps60_checked : replay facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.polynomial 33,[53],⟨areaIndex (2,4,5),false,(842831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[745, 49, 52, 785, 97, 778, 16],⟨areaIndex (1,7,8),true,(34533/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[746, 50, 53, 786, 791, 44, 48],⟨areaIndex (2,8,9),true,(56549/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,0,1, true⟩,[102, 757, 106, 54, 753, 107],⟨areaIndex (0,1,8),false,(442963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,1, true⟩,[745, 774, 781, 99, 756, 11],⟨areaIndex (0,1,7),false,(266423/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[746, 775, 782, 100, 107, 85, 789],⟨areaIndex (0,7,8),true,(3049/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[6, 768, 55, 33, 803, 802, 800],⟨areaIndex (0,1,8),true,(103797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[7, 769, 56, 34, 7],⟨areaIndex (2,5,8),false,(136583/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,5, false⟩,[7, 40, 20, 778, 748, 745],⟨areaIndex (1,5,7),false,(190017/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[8, 41, 21, 779, 781, 773, 72],⟨areaIndex (3,7,9),true,(129539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, false⟩,[9, 58, 59, 23, 757, 754],⟨areaIndex (0,5,8),false,(426571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,9, true⟩,[10, 59, 60, 24, 800, 754, 753],⟨areaIndex (0,8,9),false,(331313/500000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(331313/500000)⟩, ⟨areaIndex (0,5,8),false,(426571/1000000)⟩, ⟨areaIndex (3,7,9),true,(129539/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(190017/250000)⟩, ⟨areaIndex (2,5,8),false,(136583/500000)⟩, ⟨areaIndex (0,1,8),true,(103797/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(3049/25000)⟩, ⟨areaIndex (0,1,7),false,(266423/500000)⟩, ⟨areaIndex (0,1,8),false,(442963/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(56549/500000)⟩, ⟨areaIndex (1,7,8),true,(34533/250000)⟩, ⟨areaIndex (2,4,5),false,(842831/1000000)⟩] ++ state60

theorem steps61_checked : replay facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,1,2, true⟩,[11, 60, 61, 25, 753, 752],⟨areaIndex (1,2,8),false,(120109/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, false⟩,[12, 61, 62, 26, 753, 750],⟨areaIndex (1,5,8),false,(461251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,9, true⟩,[13, 62, 63, 27, 794, 750, 749],⟨areaIndex (1,8,9),false,(142819/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[14, 63, 64, 28, 787, 779, 78],⟨areaIndex (3,8,9),true,(15091/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, false⟩,[102, 773, 52, 786, 15, 8],⟨areaIndex (2,5,7),false,(573407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,5,9, true⟩,[103, 774, 53, 787, 63, 721, 98],⟨areaIndex (5,7,9),false,(61741/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,8,9, true⟩,[104, 775, 54, 788, 15, 100],⟨areaIndex (7,8,9),false,(280961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[2, 773, 55, 68, 766, 713],⟨areaIndex (0,2,8),false,(623691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[25, 52, 783, 786, 81, 97, 21],⟨areaIndex (0,2,7),true,(374923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,5, false⟩,[26, 53, 784, 787, 766, 765],⟨areaIndex (0,5,7),false,(678477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,9, false⟩,[27, 54, 785, 788, 794, 64, 68],⟨areaIndex (2,7,9),true,(29187/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,4,5, true⟩,[28, 55, 786, 789, 28],⟨areaIndex (4,5,7),false,(134827/500000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(134827/500000)⟩, ⟨areaIndex (2,7,9),true,(29187/250000)⟩, ⟨areaIndex (0,5,7),false,(678477/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(374923/1000000)⟩, ⟨areaIndex (0,2,8),false,(623691/1000000)⟩, ⟨areaIndex (7,8,9),false,(280961/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(61741/125000)⟩, ⟨areaIndex (2,5,7),false,(573407/1000000)⟩, ⟨areaIndex (3,8,9),true,(15091/62500)⟩,
   ⟨areaIndex (1,8,9),false,(142819/200000)⟩, ⟨areaIndex (1,5,8),false,(461251/1000000)⟩, ⟨areaIndex (1,2,8),false,(120109/200000)⟩] ++ state61

theorem steps62_checked : replay facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[109, 781, 784, 790, 820, 819, 17],⟨areaIndex (0,1,7),true,(26263/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, true⟩,[110, 782, 785, 791, 771, 118],⟨areaIndex (0,3,7),false,(57993/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,8, false⟩,[111, 783, 786, 792, 119, 118],⟨areaIndex (0,7,8),false,(158983/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[112, 784, 787, 793, 74, 48, 52],⟨areaIndex (0,7,9),true,(369007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,1,2, false⟩,[113, 785, 788, 794, 86, 102, 32],⟨areaIndex (1,2,7),true,(327001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,3, true⟩,[114, 786, 789, 795, 768, 119],⟨areaIndex (1,3,7),false,(60479/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,1,8, false⟩,[115, 787, 790, 796, 120, 119],⟨areaIndex (1,7,8),false,(185387/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,9, false⟩,[116, 788, 791, 797, 75, 47, 33],⟨areaIndex (1,7,9),true,(339261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,2,3, true⟩,[117, 789, 792, 798, 729, 119],⟨areaIndex (2,3,7),false,(16133/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,2,4, true⟩,[118, 790, 793, 799, 86, 119],⟨areaIndex (2,4,7),false,(167007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,3,9, false⟩,[119, 791, 794, 800, 739, 118],⟨areaIndex (3,7,9),false,(197787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,4,9, false⟩,[120, 792, 795, 801, 799, 117],⟨areaIndex (4,7,9),false,(46463/250000)⟩⟩]

def state63 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(46463/250000)⟩, ⟨areaIndex (3,7,9),false,(197787/1000000)⟩, ⟨areaIndex (2,4,7),false,(167007/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(16133/62500)⟩, ⟨areaIndex (1,7,9),true,(339261/1000000)⟩, ⟨areaIndex (1,7,8),false,(185387/500000)⟩,
   ⟨areaIndex (1,3,7),false,(60479/125000)⟩, ⟨areaIndex (1,2,7),true,(327001/1000000)⟩, ⟨areaIndex (0,7,9),true,(369007/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(158983/500000)⟩, ⟨areaIndex (0,3,7),false,(57993/125000)⟩, ⟨areaIndex (0,1,7),true,(26263/200000)⟩] ++ state62

theorem steps63_checked : replay facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,3, true⟩,[42, 789, 20, 798, 781, 83],⟨areaIndex (0,3,8),false,(517247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,4, true⟩,[43, 790, 21, 799, 61, 781, 58],⟨areaIndex (0,4,8),false,(5108/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[44, 791, 22, 800, 61, 90],⟨areaIndex (0,5,8),true,(87549/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[45, 792, 23, 801, 777, 83],⟨areaIndex (1,3,8),false,(295051/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,4, true⟩,[46, 793, 24, 802, 59, 777, 56],⟨areaIndex (1,4,8),false,(1003/2500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[47, 794, 25, 803, 59, 81],⟨areaIndex (1,5,8),true,(40479/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[48, 795, 26, 804, 42, 814],⟨areaIndex (2,3,8),false,(12327/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[49, 796, 27, 805, 96, 42, 85],⟨areaIndex (2,4,8),false,(486177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[50, 797, 28, 806, 49, 749],⟨areaIndex (3,4,8),false,(2607/8000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[51, 798, 29, 807, 51],⟨areaIndex (3,8,9),false,(333901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[52, 799, 30, 808, 57, 804],⟨areaIndex (4,5,8),true,(188521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,7, false⟩,[53, 800, 31, 809, 813, 23, 80],⟨areaIndex (4,7,8),false,(68553/500000)⟩⟩]

def state64 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(68553/500000)⟩, ⟨areaIndex (4,5,8),true,(188521/1000000)⟩, ⟨areaIndex (3,8,9),false,(333901/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(2607/8000)⟩, ⟨areaIndex (2,4,8),false,(486177/1000000)⟩, ⟨areaIndex (2,3,8),false,(12327/31250)⟩,
   ⟨areaIndex (1,5,8),true,(40479/250000)⟩, ⟨areaIndex (1,4,8),false,(1003/2500)⟩, ⟨areaIndex (1,3,8),false,(295051/500000)⟩,
   ⟨areaIndex (0,5,8),true,(87549/500000)⟩, ⟨areaIndex (0,4,8),false,(5108/15625)⟩, ⟨areaIndex (0,3,8),false,(517247/1000000)⟩] ++ state63

theorem steps64_checked : replay facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[54, 801, 32, 810, 812, 752],⟨areaIndex (4,8,9),false,(488677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,5,9, true⟩,[55, 802, 33, 811, 55],⟨areaIndex (5,8,9),false,(37089/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[754, 803, 60, 3, 127, 51, 839],⟨areaIndex (0,2,8),true,(10193/31250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[755, 804, 61, 4, 822, 97],⟨areaIndex (2,5,8),true,(118299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[756, 805, 62, 5, 759, 758],⟨areaIndex (2,8,9),false,(232681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,3,5, true⟩,[757, 806, 63, 6, 64, 59],⟨areaIndex (3,5,8),false,(80149/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,4,5, true⟩,[758, 807, 64, 7, 758],⟨areaIndex (4,5,8),false,(153483/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,9, true⟩,[6, 90, 88, 812, 762, 2],⟨areaIndex (2,7,9),false,(231459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,3,5, false⟩,[7, 91, 89, 813, 61, 818, 119],⟨areaIndex (3,5,7),false,(166197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,4,5, false⟩,[8, 92, 90, 814, 10, 815],⟨areaIndex (4,5,7),true,(87001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,5,8, true⟩,[9, 93, 91, 815, 3, 811],⟨areaIndex (5,7,8),false,(81289/500000)⟩⟩]

def state65 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(81289/500000)⟩, ⟨areaIndex (4,5,7),true,(87001/500000)⟩, ⟨areaIndex (3,5,7),false,(166197/1000000)⟩,
   ⟨areaIndex (2,7,9),false,(231459/1000000)⟩, ⟨areaIndex (4,5,8),false,(153483/500000)⟩, ⟨areaIndex (3,5,8),false,(80149/500000)⟩,
   ⟨areaIndex (2,8,9),false,(232681/1000000)⟩, ⟨areaIndex (2,5,8),true,(118299/1000000)⟩, ⟨areaIndex (0,2,8),true,(10193/31250)⟩,
   ⟨areaIndex (5,8,9),false,(37089/200000)⟩, ⟨areaIndex (4,8,9),false,(488677/1000000)⟩] ++ state64

theorem steps65_checked : replay facts clauses state64 steps65 = some state65 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(12170106927/25000000000)⟩, ⟨areaIndex (0,1,3),true,(6058553573/40000000000)⟩,
   ⟨areaIndex (0,1,3),false,(308651/500000)⟩, ⟨areaIndex (0,1,4),true,(383334423/2500000000)⟩, ⟨areaIndex (0,1,4),false,(624537/1000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(2149171041/5000000000)⟩, ⟨areaIndex (0,1,7),true,(26263/200000)⟩,
   ⟨areaIndex (0,1,7),false,(266423/500000)⟩, ⟨areaIndex (0,1,8),true,(103797/1000000)⟩, ⟨areaIndex (0,1,8),false,(442963/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,9),false,(662518555023/1000000000000)⟩, ⟨areaIndex (0,2,3),true,(284077/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(319101/500000)⟩, ⟨areaIndex (0,2,4),true,(55771/100000)⟩, ⟨areaIndex (0,2,4),false,(219713/250000)⟩,
   ⟨areaIndex (0,2,5),true,(455547/1000000)⟩, ⟨areaIndex (0,2,5),false,(966517487/1250000000)⟩, ⟨areaIndex (0,2,7),true,(374923/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(164059/250000)⟩, ⟨areaIndex (0,2,8),true,(10193/31250)⟩, ⟨areaIndex (0,2,8),false,(623691/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,9),false,(36103/125000)⟩, ⟨areaIndex (0,3,4),true,(191349/500000)⟩,
   ⟨areaIndex (0,3,4),false,(146268092497/200000000000)⟩, ⟨areaIndex (0,3,5),true,(130961/250000)⟩, ⟨areaIndex (0,3,5),false,(4399/5000)⟩,
   ⟨areaIndex (0,3,7),true,(98349/500000)⟩, ⟨areaIndex (0,3,7),false,(57993/125000)⟩, ⟨areaIndex (0,3,8),true,(32057/125000)⟩,
   ⟨areaIndex (0,3,8),false,(517247/1000000)⟩, ⟨areaIndex (0,3,9),true,(53439/200000)⟩, ⟨areaIndex (0,3,9),false,(599119/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(455547/1000000)⟩, ⟨areaIndex (0,4,5),false,(966517487/1250000000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),false,(275877/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(5108/15625)⟩,
   ⟨areaIndex (0,4,9),true,(17683/31250)⟩, ⟨areaIndex (0,4,9),false,(439899498049/500000000000)⟩, ⟨areaIndex (0,5,7),true,(388891/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(678477/1000000)⟩, ⟨areaIndex (0,5,8),true,(87549/500000)⟩, ⟨areaIndex (0,5,8),false,(426571/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(91003/200000)⟩, ⟨areaIndex (0,5,9),false,(4399/5000)⟩, ⟨areaIndex (0,7,8),true,(3049/25000)⟩,
   ⟨areaIndex (0,7,8),false,(158983/500000)⟩, ⟨areaIndex (0,7,9),true,(369007/1000000)⟩, ⟨areaIndex (0,7,9),false,(80721/125000)⟩,
   ⟨areaIndex (0,8,9),true,(164081/500000)⟩, ⟨areaIndex (0,8,9),false,(331313/500000)⟩, ⟨areaIndex (1,2,3),true,(31031/125000)⟩,
   ⟨areaIndex (1,2,3),false,(62703/100000)⟩, ⟨areaIndex (1,2,4),true,(508519/1000000)⟩, ⟨areaIndex (1,2,4),false,(773147/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(336159/1000000)⟩, ⟨areaIndex (1,2,5),false,(773147/1000000)⟩, ⟨areaIndex (1,2,7),true,(327001/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(587147/1000000)⟩, ⟨areaIndex (1,2,8),true,(266157/1000000)⟩, ⟨areaIndex (1,2,8),false,(120109/200000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(133919/500000)⟩, ⟨areaIndex (1,3,4),true,(375463/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(72947053261/100000000000)⟩, ⟨areaIndex (1,3,5),true,(63209/125000)⟩, ⟨areaIndex (1,3,5),false,(197615443187/200000000000)⟩,
   ⟨areaIndex (1,3,7),true,(189463/1000000)⟩, ⟨areaIndex (1,3,7),false,(60479/125000)⟩, ⟨areaIndex (1,3,8),true,(15931/62500)⟩,
   ⟨areaIndex (1,3,8),false,(295051/500000)⟩, ⟨areaIndex (1,3,9),true,(248663/1000000)⟩, ⟨areaIndex (1,3,9),false,(58243/100000)⟩,
   ⟨areaIndex (1,4,5),true,(235949/500000)⟩, ⟨areaIndex (1,4,5),false,(219713/250000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),false,(120859/500000)⟩, ⟨areaIndex (1,4,8),true,(6161/50000)⟩, ⟨areaIndex (1,4,8),false,(1003/2500)⟩,
   ⟨areaIndex (1,4,9),true,(134267/250000)⟩, ⟨areaIndex (1,4,9),false,(211666359577/250000000000)⟩, ⟨areaIndex (1,5,7),true,(391223/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(190017/250000)⟩, ⟨areaIndex (1,5,8),true,(40479/250000)⟩, ⟨areaIndex (1,5,8),false,(461251/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(49937/125000)⟩, ⟨areaIndex (1,5,9),false,(193592945117/200000000000)⟩, ⟨areaIndex (1,7,8),true,(34533/250000)⟩,
   ⟨areaIndex (1,7,8),false,(185387/500000)⟩, ⟨areaIndex (1,7,9),true,(339261/1000000)⟩, ⟨areaIndex (1,7,9),false,(39487/62500)⟩,
   ⟨areaIndex (1,8,9),true,(140139/500000)⟩, ⟨areaIndex (1,8,9),false,(142819/200000)⟩, ⟨areaIndex (2,3,4),true,(157169/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),true,(485153/1000000)⟩, ⟨areaIndex (2,3,5),false,(640103/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(75257/500000)⟩, ⟨areaIndex (2,3,7),false,(16133/62500)⟩, ⟨areaIndex (2,3,8),true,(273937/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(12327/31250)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(209301/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,5),false,(842831/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),false,(167007/1000000)⟩, ⟨areaIndex (2,4,8),true,(188927/500000)⟩, ⟨areaIndex (2,4,8),false,(486177/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(150989/1000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,5,7),true,(40307/100000)⟩,
   ⟨areaIndex (2,5,7),false,(573407/1000000)⟩, ⟨areaIndex (2,5,8),true,(118299/1000000)⟩, ⟨areaIndex (2,5,8),false,(136583/500000)⟩,
   ⟨areaIndex (2,5,9),true,(151367/1000000)⟩, ⟨areaIndex (2,5,9),false,(153/500)⟩, ⟨areaIndex (2,7,8),true,(95927/500000)⟩,
   ⟨areaIndex (2,7,8),false,(60313/200000)⟩, ⟨areaIndex (2,7,9),true,(29187/250000)⟩, ⟨areaIndex (2,7,9),false,(231459/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(56549/500000)⟩, ⟨areaIndex (2,8,9),false,(232681/1000000)⟩, ⟨areaIndex (3,4,5),true,(359897/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(227827/500000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),false,(142501/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,8),false,(2607/8000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(92899/500000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(166197/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(80149/500000)⟩, ⟨areaIndex (3,5,9),true,(26509/62500)⟩,
   ⟨areaIndex (3,5,9),false,(519901/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),false,(142501/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(129539/1000000)⟩, ⟨areaIndex (3,7,9),false,(197787/1000000)⟩, ⟨areaIndex (3,8,9),true,(15091/62500)⟩,
   ⟨areaIndex (3,8,9),false,(333901/1000000)⟩, ⟨areaIndex (4,5,7),true,(87001/500000)⟩, ⟨areaIndex (4,5,7),false,(134827/500000)⟩,
   ⟨areaIndex (4,5,8),true,(188521/1000000)⟩, ⟨areaIndex (4,5,8),false,(153483/500000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (4,5,9),false,(393399/500000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),false,(68553/500000)⟩,
   ⟨areaIndex (4,7,9),true,(27171/250000)⟩, ⟨areaIndex (4,7,9),false,(46463/250000)⟩, ⟨areaIndex (4,8,9),true,(24177/62500)⟩,
   ⟨areaIndex (4,8,9),false,(488677/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),false,(81289/500000)⟩,
   ⟨areaIndex (5,7,9),true,(92787/250000)⟩, ⟨areaIndex (5,7,9),false,(61741/125000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),false,(37089/200000)⟩, ⟨areaIndex (7,8,9),true,(46287/250000)⟩, ⟨areaIndex (7,8,9),false,(280961/1000000)⟩]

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
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hb56 := replay_sound hs hx hr hb55 steps55_checked
  have hb57 := replay_sound hs hx hr hb56 steps56_checked
  have hb58 := replay_sound hs hx hr hb57 steps57_checked
  have hb59 := replay_sound hs hx hr hb58 steps58_checked
  have hb60 := replay_sound hs hx hr hb59 steps59_checked
  have hb61 := replay_sound hs hx hr hb60 steps60_checked
  have hb62 := replay_sound hs hx hr hb61 steps61_checked
  have hb63 := replay_sound hs hx hr hb62 steps62_checked
  have hb64 := replay_sound hs hx hr hb63 steps63_checked
  have hb65 := replay_sound hs hx hr hb64 steps64_checked
  have hb66 := replay_sound hs hx hr hb65 steps65_checked
  have hsub : exported.all (state65.contains) = true := by decide +kernel
  intro e he
  exact hb66 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmppmmmStage0
