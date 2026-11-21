module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmmmmm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmmmmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((3487/25000),(198743/500000)), ((119437/1000000),(51539/200000)), ((640107/1000000),(155927/200000)), ((823219/1000000),(907/1000)), ((152699/1000000),(51539/200000)), ((823219/1000000),(458881/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((360053/500000),(418539/500000)), ((518277/1000000),(633573/1000000)), ((403593/1000000),(570047/1000000)), ((498367/1000000),(676053/1000000)), ((445209/500000),(1)), ((6981/50000),(10711/50000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) false, Bracket.fact (4,7,9) false, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) false, Bracket.fact (5,7,9) false, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(201680735847/500000000000)⟩, ⟨areaIndex (4,5,9),false,(70588208861/200000000000)⟩, ⟨areaIndex (3,8,9),false,(22883540183/50000000000)⟩,
   ⟨areaIndex (3,5,9),false,(192139830371/250000000000)⟩, ⟨areaIndex (3,5,7),false,(97933804807/250000000000)⟩, ⟨areaIndex (3,4,8),false,(401701000533/1000000000000)⟩,
   ⟨areaIndex (3,4,5),false,(176781/1000000)⟩, ⟨areaIndex (2,4,9),false,(725477409/1562500000)⟩, ⟨areaIndex (2,3,9),false,(13808734517/50000000000)⟩,
   ⟨areaIndex (2,3,5),false,(455436584233/500000000000)⟩, ⟨areaIndex (2,3,4),false,(100246507/125000000)⟩, ⟨areaIndex (1,4,9),false,(21897973989/25000000000)⟩,
   ⟨areaIndex (1,3,9),false,(33786321747/50000000000)⟩, ⟨areaIndex (1,3,5),false,(458238309503/500000000000)⟩, ⟨areaIndex (1,3,4),false,(426590544811/500000000000)⟩,
   ⟨areaIndex (1,2,9),false,(3535690389/25000000000)⟩, ⟨areaIndex (1,2,4),false,(330099/500000)⟩, ⟨areaIndex (1,2,3),false,(299399793/500000000)⟩,
   ⟨areaIndex (0,4,9),false,(43024931107/50000000000)⟩, ⟨areaIndex (0,3,5),false,(389141/500000)⟩, ⟨areaIndex (0,3,4),false,(756113738439/1000000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,4,8),true,(185249578923/1000000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(200051309177/1000000000000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(6024451847/31250000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(823219/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,5,9),true,(556848971237/1000000000000)⟩, ⟨areaIndex (1,4,5),true,(73409455189/500000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(823219/1000000)⟩, ⟨areaIndex (1,3,4),true,(148461/200000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(78702206057/250000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(267036756451/500000000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(425733/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(272514673431/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(13949035741/31250000000)⟩, ⟨areaIndex (0,2,3),true,(577146120073/1000000000000)⟩,
   ⟨areaIndex (0,1,9),true,(6210611191/50000000000)⟩, ⟨areaIndex (0,1,7),true,(145682762169/1000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(1550954797/12500000000)⟩, ⟨areaIndex (0,1,3),true,(221143734943/1000000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (201680735847/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (70588208861/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (22883540183/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (192139830371/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,7) true false
      [((-1),[9]), ((-1),[5, 8]), ((1),[5]), ((1),[3, 8])] (97933804807/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,8) true false
      [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((1),[]), ((1),[3, 10])] (401701000533/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (176781/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (725477409/1562500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (13808734517/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (455436584233/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (100246507/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (21897973989/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (33786321747/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (458238309503/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (426590544811/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (3535690389/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (330099/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (299399793/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (43024931107/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (389141/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (756113738439/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,8) true true
      [((-1),[4, 11]), ((1),[3, 4]), ((1),[11]), ((1),[10]), ((-1),[]), ((-1),[3, 10])] (185249578923/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,9) false true
      [((-1),[2, 13]), ((-1),[5, 12]), ((1),[2, 5])] (200051309177/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (6024451847/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (823219/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (556848971237/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (73409455189/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (823219/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (148461/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (78702206057/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,9) false true
      [((1),[13]), ((-1),[0]), ((-1),[3, 12]), ((1),[0, 12])] (267036756451/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (425733/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (272514673431/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (13949035741/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (577146120073/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (6210611191/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (145682762169/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (1550954797/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (221143734943/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (4,5,9) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,2,5,7,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,2,5,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,3,4,7,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,3,4,5,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 1 3 5 8 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 3 2 4 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 3 2 5 7 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 0 3 5 7 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 3 2 4 5 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 3 4 5 7 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 4 0 3 5 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 4 0 3 8 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 4 8 2 3 5 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 5 9 1 2 3 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 7 9 1 2 3 5

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 8 9 2 3 4 5

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,3,5,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,2,3,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,3,5,7)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (2,3,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (2,4,8,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,5,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (4,5,8,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (5,7,8,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def terms35 : SignedPoly := [((-1),[(5,7,9),(4,5,9)]), ((2697/5000),[(5,7,9)]), ((-2697/5000),[(4,7,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 9) (b := 5) (c := 4) (d := 7) (sg := false) (ps := [8]) (i := 0) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms36 : SignedPoly := [((43019/50000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((43019/50000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms41 : SignedPoly := [((-1),[(2,4,9),(4,5,9)]), ((346921/250000),[(2,4,9)]), ((-346921/250000),[(2,5,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 5)
        (c := 0) (d := 2) (e := 9) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := box_seed hbox hs (0,2,5) true true
          [((-1),[2, 5]), ((1),[0, 2])] (272514673431/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((261/500) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := box_seed hbox hs (0,2,9) true true
          [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (6214255881/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((44/125) : ℝ)^2 ≤ sarea (W 0) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (261/500))
        (w := (44/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms42 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .fan (0,5,7) 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (1,2,3) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (1,5,7) 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (2,5,7) 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨8,3,4,5,9⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 1 5 0 2 3 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 2 4 0 5 7 8

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 2 4 3 5 7 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 2 8 3 4 5 9

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 4 8 1 2 3 5

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 4 8 1 2 3 9

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 5 7 2 3 4 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 8 9 1 3 4 5

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (2,4,7,8)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .fan (0,3,5) 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (1,3,9) 7

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨8,4,5,7,9⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 3 5 1 2 4 9

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 4 8 0 2 3 5

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 4 8 2 3 7 9

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 4 9 0 1 3 8

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 5 8 2 3 4 9

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 7 8 2 3 4 5

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (0,3,4,8)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (1,2,4,9)

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨5,1,2,4,9⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 1 5 0 2 3 4

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 7 8 1 2 4 9

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 7 9 2 3 4 5

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 8 9 1 2 4 5

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .affine (1,4,8,9)

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .fan (2,3,4) 8

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .fan (2,3,8) 7

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .fan (2,4,7) 8

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .fan (3,8,9) 7

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .plucker ⟨4,3,5,7,9⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .plucker ⟨7,3,4,5,8⟩

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .six 1 3 2 5 7 9

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .six 2 3 1 5 7 9

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .six 2 3 4 5 7 8

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .six 3 4 2 5 7 9

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .six 4 8 1 2 5 9

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .six 5 9 1 3 7 8

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .affine (1,2,4,5)

def clause100 : Clause := [(relation100.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   clause35_holds S hs,
   clause36_holds S hbox hs,
   clause37_holds S hbox hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hbox hs,
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 33, 24],⟨areaIndex (2,8,9),false,(139153/500000)⟩⟩, .regular ⟨.polynomial 1,[2, 25, 22],⟨areaIndex (4,5,8),false,(83471/500000)⟩⟩,
   .regular ⟨.polynomial 2,[40, 35, 38, 36, 12],⟨areaIndex (2,5,8),true,(162531/1000000)⟩⟩, .regular ⟨.polynomial 3,[61, 40, 56, 45, 20],⟨areaIndex (0,3,7),true,(61991/500000)⟩⟩,
   .regular ⟨.polynomial 4,[62, 32, 53, 48, 24],⟨areaIndex (1,3,8),true,(72741/500000)⟩⟩, .regular ⟨.polynomial 5,[49, 42, 47, 44, 22],⟨areaIndex (3,4,7),true,(223073/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[49, 43, 48, 44, 10],⟨areaIndex (1,2,3),true,(390873/1000000)⟩⟩, .regular ⟨.polynomial 6,[50, 44, 49, 45, 24],⟨areaIndex (3,5,7),true,(255709/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[47, 35, 16, 14, 17],⟨areaIndex (3,4,9),true,(475163/1000000)⟩⟩, .regular ⟨.polynomial 8,[46, 36, 44, 1, 18],⟨areaIndex (3,7,9),true,(19393/200000)⟩⟩,
   .regular ⟨.polynomial 9,[49, 34, 43, 1, 17],⟨areaIndex (3,4,8),true,(117091/500000)⟩⟩, .regular ⟨.polynomial 10,[45, 35, 44, 36, 18],⟨areaIndex (4,5,8),true,(94497/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(94497/1000000)⟩, ⟨areaIndex (3,4,8),true,(117091/500000)⟩, ⟨areaIndex (3,7,9),true,(19393/200000)⟩,
   ⟨areaIndex (3,4,9),true,(475163/1000000)⟩, ⟨areaIndex (3,5,7),true,(255709/1000000)⟩, ⟨areaIndex (1,2,3),true,(390873/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(223073/1000000)⟩, ⟨areaIndex (1,3,8),true,(72741/500000)⟩, ⟨areaIndex (0,3,7),true,(61991/500000)⟩,
   ⟨areaIndex (2,5,8),true,(162531/1000000)⟩, ⟨areaIndex (4,5,8),false,(83471/500000)⟩, ⟨areaIndex (2,8,9),false,(139153/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[50, 34, 43, 4, 15],⟨areaIndex (2,5,7),true,(365401/1000000)⟩⟩, .regular ⟨.polynomial 12,[42, 35, 5, 38, 16],⟨areaIndex (4,5,7),true,(126587/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 35, 41, 37, 14],⟨areaIndex (3,5,8),true,(218967/1000000)⟩⟩, .regular ⟨.polynomial 14,[6, 36, 42, 39, 16],⟨areaIndex (3,8,9),true,(154037/500000)⟩⟩,
   .regular ⟨.polynomial 15,[1, 70, 37, 74, 0, 72, 19],⟨areaIndex (0,1,8),true,(99427/1000000)⟩⟩, .regular ⟨.polynomial 16,[50, 65, 41, 70, 49, 66, 37],⟨areaIndex (2,8,9),true,(170993/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 67, 41, 71, 15, 14, 37],⟨areaIndex (2,7,8),true,(3463/25000)⟩⟩, .regular ⟨.polynomial 18,[42, 67, 40, 15, 41, 68, 38],⟨areaIndex (7,8,9),true,(27993/250000)⟩⟩,
   .regular ⟨.polynomial 19,[54, 15, 8, 13, 53, 63, 34],⟨areaIndex (2,5,8),true,(165899/1000000)⟩⟩, .regular ⟨.polynomial 20,[7, 16, 44, 65, 9, 63, 34],⟨areaIndex (4,7,8),true,(105009/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[72, 55, 7, 74, 71, 56, 32],⟨areaIndex (0,5,8),true,(121/625)⟩⟩, .regular ⟨.polynomial 22,[72, 55, 7, 75, 71, 56, 33],⟨areaIndex (0,8,9),true,(132879/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(132879/500000)⟩, ⟨areaIndex (0,5,8),true,(121/625)⟩, ⟨areaIndex (4,7,8),true,(105009/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(165899/1000000)⟩, ⟨areaIndex (7,8,9),true,(27993/250000)⟩, ⟨areaIndex (2,7,8),true,(3463/25000)⟩,
   ⟨areaIndex (2,8,9),true,(170993/1000000)⟩, ⟨areaIndex (0,1,8),true,(99427/1000000)⟩, ⟨areaIndex (3,8,9),true,(154037/500000)⟩,
   ⟨areaIndex (3,5,8),true,(218967/1000000)⟩, ⟨areaIndex (4,5,7),true,(126587/1000000)⟩, ⟨areaIndex (2,5,7),true,(365401/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[62, 48, 51, 57, 32, 22, 29],⟨areaIndex (2,5,9),true,(59121/250000)⟩⟩, .regular ⟨.polynomial 24,[18, 47, 62, 65, 67, 0, 28],⟨areaIndex (1,2,7),true,(237891/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[19, 48, 69, 56, 72, 16, 35],⟨areaIndex (1,7,9),true,(237287/1000000)⟩⟩, .regular ⟨.polynomial 26,[66, 48, 65, 51, 33, 26, 29],⟨areaIndex (2,4,5),true,(50201/250000)⟩⟩,
   .regular ⟨.polynomial 27,[77, 5, 13],⟨areaIndex (0,3,5),true,(505567/1000000)⟩⟩, .regular ⟨.polynomial 28,[3, 71, 66],⟨areaIndex (1,2,3),true,(423891/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[73, 72, 34],⟨areaIndex (1,5,7),true,(524483/1000000)⟩⟩, .regular ⟨.polynomial 30,[68, 12, 57],⟨areaIndex (2,3,8),true,(8113/25000)⟩⟩,
   .regular ⟨.polynomial 31,[65, 14, 56],⟨areaIndex (2,4,9),true,(356993/1000000)⟩⟩, .regular ⟨.polynomial 32,[12, 14, 56],⟨areaIndex (2,5,7),true,(397419/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[22, 58, 55],⟨areaIndex (4,5,9),true,(280497/1000000)⟩⟩, .regular ⟨.polynomial 34,[58, 56, 15],⟨areaIndex (5,7,9),true,(74493/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(74493/250000)⟩, ⟨areaIndex (4,5,9),true,(280497/1000000)⟩, ⟨areaIndex (2,5,7),true,(397419/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(356993/1000000)⟩, ⟨areaIndex (2,3,8),true,(8113/25000)⟩, ⟨areaIndex (1,5,7),true,(524483/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(423891/1000000)⟩, ⟨areaIndex (0,3,5),true,(505567/1000000)⟩, ⟨areaIndex (2,4,5),true,(50201/250000)⟩,
   ⟨areaIndex (1,7,9),true,(237287/1000000)⟩, ⟨areaIndex (1,2,7),true,(237891/1000000)⟩, ⟨areaIndex (2,5,9),true,(59121/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.support 35 ⟨areaIndex (5,7,9), areaIndex (4,5,9), areaIndex (4,7,9), (2697/5000)⟩ [0, 37] ⟨areaIndex (4,7,9),true,(51501/500000)⟩, .regular ⟨.polynomial 36,[2],⟨areaIndex (3,4,9),false,(579883/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[67],⟨areaIndex (3,5,9),false,(38369/50000)⟩⟩, .regular ⟨.polynomial 37,[66],⟨areaIndex (3,4,5),false,(8319/50000)⟩⟩,
   .regular ⟨.polynomial 38,[10],⟨areaIndex (1,2,5),true,(423891/1000000)⟩⟩, .regular ⟨.polynomial 39,[70],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 40,[81],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 40,[15],⟨areaIndex (2,3,4),false,(199799/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[63, 29, 21, 93, 99, 86, 13],⟨areaIndex (1,7,8),true,(159381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,9, true⟩,[62, 82, 87, 19, 90, 57],⟨areaIndex (1,7,9),false,(112847/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[58, 36, 19, 88, 29, 95, 22],⟨areaIndex (0,7,8),true,(58849/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[3, 36, 80, 15, 106, 105, 104],⟨areaIndex (0,1,8),true,(12053/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(12053/100000)⟩, ⟨areaIndex (0,7,8),true,(58849/500000)⟩, ⟨areaIndex (1,7,9),false,(112847/250000)⟩,
   ⟨areaIndex (1,7,8),true,(159381/1000000)⟩, ⟨areaIndex (2,3,4),false,(199799/250000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(423891/1000000)⟩, ⟨areaIndex (3,4,5),false,(8319/50000)⟩,
   ⟨areaIndex (3,5,9),false,(38369/50000)⟩, ⟨areaIndex (3,4,9),false,(579883/1000000)⟩, ⟨areaIndex (4,7,9),true,(51501/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[4, 37, 81, 16, 99, 19, 95],⟨areaIndex (0,5,8),true,(19361/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[5, 38, 82, 17, 8, 92, 90],⟨areaIndex (1,5,8),true,(306717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[6, 39, 83, 18, 88, 22],⟨areaIndex (2,5,8),true,(177333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[7, 40, 84, 19, 8, 11],⟨areaIndex (4,5,8),false,(331/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[10, 44, 18, 89, 8, 24],⟨areaIndex (2,4,7),false,(94269/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[11, 45, 19, 90, 11],⟨areaIndex (2,5,7),false,(558291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[12, 46, 20, 91, 89, 81],⟨areaIndex (3,7,9),true,(97379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[62, 79, 37, 88, 100, 66],⟨areaIndex (1,8,9),false,(633/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,3,9, false⟩,[63, 80, 38, 89, 64, 18],⟨areaIndex (3,8,9),false,(402901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[64, 81, 39, 90, 29, 22],⟨areaIndex (4,5,8),true,(24101/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,9, true⟩,[20, 21, 3, 52, 19, 59],⟨areaIndex (5,7,9),false,(50323/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[20, 23, 4, 51, 117, 115, 113],⟨areaIndex (0,1,7),true,(76579/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(76579/500000)⟩, ⟨areaIndex (5,7,9),false,(50323/125000)⟩, ⟨areaIndex (4,5,8),true,(24101/250000)⟩,
   ⟨areaIndex (3,8,9),false,(402901/1000000)⟩, ⟨areaIndex (1,8,9),false,(633/1250)⟩, ⟨areaIndex (3,7,9),true,(97379/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(558291/1000000)⟩, ⟨areaIndex (2,4,7),false,(94269/200000)⟩, ⟨areaIndex (4,5,8),false,(331/2000)⟩,
   ⟨areaIndex (2,5,8),true,(177333/1000000)⟩, ⟨areaIndex (1,5,8),true,(306717/1000000)⟩, ⟨areaIndex (0,5,8),true,(19361/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[21, 24, 5, 52, 30, 19, 105],⟨areaIndex (1,2,7),true,(263473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[4, 41, 6, 87, 90, 3, 26],⟨areaIndex (4,5,7),true,(137101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,4, false⟩,[63, 83, 86, 4, 103, 73],⟨areaIndex (1,4,8),false,(375623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, true⟩,[64, 84, 87, 5, 23, 25],⟨areaIndex (3,4,8),false,(159063/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[5, 44, 85, 87, 56, 91],⟨areaIndex (3,5,8),true,(21939/100000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[6, 45, 86, 88, 3, 30],⟨areaIndex (4,5,8),true,(24117/250000)⟩⟩,
   .support 41 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (346921/250000)⟩ [33, 67] ⟨areaIndex (2,5,9),true,(66549/250000)⟩, .regular ⟨.polynomial 42,[93, 45],⟨areaIndex (2,3,4),true,(704859/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[19, 21, 91],⟨areaIndex (0,5,7),true,(101077/250000)⟩⟩, .regular ⟨.polynomial 44,[8, 111, 106],⟨areaIndex (1,2,3),true,(449473/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[20, 25, 93],⟨areaIndex (1,5,7),true,(279549/500000)⟩⟩, .regular ⟨.polynomial 46,[20, 52, 94],⟨areaIndex (2,5,7),true,(408853/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(408853/1000000)⟩, ⟨areaIndex (1,5,7),true,(279549/500000)⟩, ⟨areaIndex (1,2,3),true,(449473/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(101077/250000)⟩, ⟨areaIndex (2,3,4),true,(704859/1000000)⟩, ⟨areaIndex (2,5,9),true,(66549/250000)⟩,
   ⟨areaIndex (4,5,8),true,(24117/250000)⟩, ⟨areaIndex (3,5,8),true,(21939/100000)⟩, ⟨areaIndex (3,4,8),false,(159063/500000)⟩,
   ⟨areaIndex (1,4,8),false,(375623/1000000)⟩, ⟨areaIndex (4,5,7),true,(137101/1000000)⟩, ⟨areaIndex (1,2,7),true,(263473/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 1,[6, 96, 93],⟨areaIndex (4,5,9),true,(70617/250000)⟩⟩, .regular ⟨.polynomial 47,[131, 8, 122, 116, 92],⟨areaIndex (1,3,8),true,(160707/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[118, 111, 116, 6, 91],⟨areaIndex (3,4,7),true,(5619/25000)⟩⟩, .regular ⟨.polynomial 48,[5, 102, 118, 110, 33],⟨areaIndex (1,3,9),true,(53541/125000)⟩⟩,
   .regular ⟨.polynomial 7,[8, 103, 84, 36, 34],⟨areaIndex (3,4,9),true,(122167/250000)⟩⟩, .regular ⟨.polynomial 49,[9, 4, 84, 37, 39],⟨areaIndex (2,4,5),true,(105063/500000)⟩⟩,
   .regular ⟨.polynomial 9,[10, 102, 111, 1, 85],⟨areaIndex (3,4,8),true,(119531/500000)⟩⟩, .regular ⟨.polynomial 50,[38, 106, 122, 12, 37],⟨areaIndex (1,5,9),true,(565951/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[48, 104, 113, 64, 16],⟨areaIndex (2,8,9),true,(18493/100000)⟩⟩, .regular ⟨.polynomial 52,[2, 102, 16, 105, 24],⟨areaIndex (4,5,8),true,(52911/500000)⟩⟩,
   .regular ⟨.polynomial 17,[10, 131, 105, 135, 31, 78, 101],⟨areaIndex (2,7,8),true,(14607/100000)⟩⟩, .regular ⟨.polynomial 18,[106, 131, 104, 79, 47, 132, 102],⟨areaIndex (7,8,9),true,(114239/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(114239/1000000)⟩, ⟨areaIndex (2,7,8),true,(14607/100000)⟩, ⟨areaIndex (4,5,8),true,(52911/500000)⟩,
   ⟨areaIndex (2,8,9),true,(18493/100000)⟩, ⟨areaIndex (1,5,9),true,(565951/1000000)⟩, ⟨areaIndex (3,4,8),true,(119531/500000)⟩,
   ⟨areaIndex (2,4,5),true,(105063/500000)⟩, ⟨areaIndex (3,4,9),true,(122167/250000)⟩, ⟨areaIndex (1,3,9),true,(53541/125000)⟩,
   ⟨areaIndex (3,4,7),true,(5619/25000)⟩, ⟨areaIndex (1,3,8),true,(160707/1000000)⟩, ⟨areaIndex (4,5,9),true,(70617/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 20,[22, 10, 107, 128, 2, 126, 97],⟨areaIndex (4,7,8),true,(22021/200000)⟩⟩, .regular ⟨.polynomial 53,[138, 35, 53, 141, 134, 44, 98],⟨areaIndex (0,2,8),true,(134549/500000)⟩⟩,
   .regular ⟨.polynomial 54,[17, 119, 109, 138, 39, 8, 33],⟨areaIndex (0,5,8),true,(44063/200000)⟩⟩, .regular ⟨.polynomial 55,[79, 120, 110, 19, 113, 9, 34],⟨areaIndex (3,5,8),true,(115493/500000)⟩⟩,
   .regular ⟨.polynomial 56,[15, 56, 115, 121, 48, 87, 50],⟨areaIndex (2,5,8),true,(189527/1000000)⟩⟩, .regular ⟨.polynomial 57,[19, 7, 132, 122, 48, 10, 47],⟨areaIndex (1,4,8),true,(248577/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[20, 114, 14, 123, 105, 26, 27],⟨areaIndex (2,3,9),true,(48777/500000)⟩⟩, .regular ⟨.polynomial 23,[129, 115, 118, 124, 99, 39, 27],⟨areaIndex (2,5,9),true,(299863/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[24, 115, 125, 84, 60, 30, 38],⟨areaIndex (3,4,8),true,(29963/125000)⟩⟩, .regular ⟨.polynomial 24,[23, 57, 130, 13, 135, 1, 54],⟨areaIndex (1,2,7),true,(139729/500000)⟩⟩,
   .regular ⟨.polynomial 25,[24, 58, 137, 124, 53, 39, 52],⟨areaIndex (1,7,9),true,(277583/1000000)⟩⟩, .regular ⟨.polynomial 60,[139, 116, 138, 119, 55, 39, 38],⟨areaIndex (1,4,5),true,(152243/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(152243/1000000)⟩, ⟨areaIndex (1,7,9),true,(277583/1000000)⟩, ⟨areaIndex (1,2,7),true,(139729/500000)⟩,
   ⟨areaIndex (3,4,8),true,(29963/125000)⟩, ⟨areaIndex (2,5,9),true,(299863/1000000)⟩, ⟨areaIndex (2,3,9),true,(48777/500000)⟩,
   ⟨areaIndex (1,4,8),true,(248577/1000000)⟩, ⟨areaIndex (2,5,8),true,(189527/1000000)⟩, ⟨areaIndex (3,5,8),true,(115493/500000)⟩,
   ⟨areaIndex (0,5,8),true,(44063/200000)⟩, ⟨areaIndex (0,2,8),true,(134549/500000)⟩, ⟨areaIndex (4,7,8),true,(22021/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 26,[28, 117, 134, 120, 56, 95, 39],⟨areaIndex (2,4,5),true,(7431/31250)⟩⟩, .regular ⟨.polynomial 26,[29, 118, 135, 121, 57, 96, 54],⟨areaIndex (3,8,9),true,(313093/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[147, 11, 10],⟨areaIndex (0,3,5),true,(544301/1000000)⟩⟩, .regular ⟨.polynomial 28,[5, 141, 136],⟨areaIndex (1,2,3),true,(232729/500000)⟩⟩,
   .regular ⟨.polynomial 30,[137, 17, 126],⟨areaIndex (2,3,8),true,(33207/100000)⟩⟩, .regular ⟨.polynomial 61,[134, 18, 16],⟨areaIndex (2,4,7),true,(13967/40000)⟩⟩,
   .regular ⟨.polynomial 31,[135, 21, 126],⟨areaIndex (2,4,9),true,(37093/100000)⟩⟩, .regular ⟨.polynomial 32,[14, 20, 126],⟨areaIndex (2,5,7),true,(428597/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[22, 128, 125],⟨areaIndex (4,5,9),true,(145911/500000)⟩⟩, .regular ⟨.polynomial 34,[128, 126, 21],⟨areaIndex (5,7,9),true,(300239/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[1],⟨areaIndex (3,4,9),false,(284279/500000)⟩⟩, .regular ⟨.polynomial 38,[7],⟨areaIndex (1,2,5),true,(232729/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(232729/500000)⟩, ⟨areaIndex (3,4,9),false,(284279/500000)⟩, ⟨areaIndex (5,7,9),true,(300239/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(145911/500000)⟩, ⟨areaIndex (2,5,7),true,(428597/1000000)⟩, ⟨areaIndex (2,4,9),true,(37093/100000)⟩,
   ⟨areaIndex (2,4,7),true,(13967/40000)⟩, ⟨areaIndex (2,3,8),true,(33207/100000)⟩, ⟨areaIndex (1,2,3),true,(232729/500000)⟩,
   ⟨areaIndex (0,3,5),true,(544301/1000000)⟩, ⟨areaIndex (3,8,9),true,(313093/1000000)⟩, ⟨areaIndex (2,4,5),true,(7431/31250)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 40,[40],⟨areaIndex (2,4,5),false,(295141/1000000)⟩⟩, .regular ⟨.polynomial 40,[12],⟨areaIndex (2,3,4),false,(23819/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[129, 22, 23, 159, 168, 153],⟨areaIndex (1,3,8),true,(82001/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[130, 23, 24, 160, 51, 153, 40],⟨areaIndex (1,7,8),true,(3331/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[129, 149, 154, 18, 64, 26, 161],⟨areaIndex (0,7,8),true,(997/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[130, 150, 155, 19, 5, 71],⟨areaIndex (2,5,7),false,(34561/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[128, 21, 24, 3, 170, 15, 161],⟨areaIndex (0,5,8),true,(224487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 40, 13, 152, 174, 173, 172],⟨areaIndex (0,1,7),true,(31099/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,4, false⟩,[6, 41, 14, 153, 6],⟨areaIndex (2,4,7),false,(13889/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[7, 24, 150, 16, 176, 175, 174],⟨areaIndex (0,1,8),true,(61087/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[8, 25, 151, 17, 10, 161, 22],⟨areaIndex (1,5,8),true,(332613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[9, 26, 152, 18, 157, 22],⟨areaIndex (2,5,8),true,(102021/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(102021/500000)⟩, ⟨areaIndex (1,5,8),true,(332613/1000000)⟩, ⟨areaIndex (0,1,8),true,(61087/500000)⟩,
   ⟨areaIndex (2,4,7),false,(13889/31250)⟩, ⟨areaIndex (0,1,7),true,(31099/200000)⟩, ⟨areaIndex (0,5,8),true,(224487/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(34561/62500)⟩, ⟨areaIndex (0,7,8),true,(997/8000)⟩, ⟨areaIndex (1,7,8),true,(3331/20000)⟩,
   ⟨areaIndex (1,3,8),true,(82001/500000)⟩, ⟨areaIndex (2,3,4),false,(23819/31250)⟩, ⟨areaIndex (2,4,5),false,(295141/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[10, 27, 153, 19, 11, 80],⟨areaIndex (4,5,8),false,(150847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[79, 113, 17, 158, 30, 148],⟨areaIndex (3,7,9),true,(98663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,3,9, false⟩,[129, 146, 41, 155, 130, 15],⟨areaIndex (3,8,9),false,(396113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[130, 147, 42, 156, 26, 18],⟨areaIndex (4,5,8),true,(106081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[10, 147, 41, 4, 56, 153, 49],⟨areaIndex (3,4,8),true,(6113/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[11, 148, 42, 5, 163, 117],⟨areaIndex (3,5,8),true,(232803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[87, 20, 4, 118, 26, 18, 171],⟨areaIndex (1,2,7),true,(71653/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[4, 43, 5, 153, 156, 3, 22],⟨areaIndex (4,5,7),true,(142937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,4, false⟩,[129, 149, 152, 4, 32, 139],⟨areaIndex (1,4,8),false,(187097/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, true⟩,[130, 150, 153, 5, 89, 22],⟨areaIndex (3,4,8),false,(312769/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[156, 45],⟨areaIndex (2,3,4),true,(141991/200000)⟩⟩, .regular ⟨.polynomial 62,[180, 16, 5],⟨areaIndex (0,3,5),true,(55029/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(55029/100000)⟩, ⟨areaIndex (2,3,4),true,(141991/200000)⟩, ⟨areaIndex (3,4,8),false,(312769/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(187097/500000)⟩, ⟨areaIndex (4,5,7),true,(142937/1000000)⟩, ⟨areaIndex (1,2,7),true,(71653/250000)⟩,
   ⟨areaIndex (3,5,8),true,(232803/1000000)⟩, ⟨areaIndex (3,4,8),true,(6113/25000)⟩, ⟨areaIndex (4,5,8),true,(106081/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(396113/1000000)⟩, ⟨areaIndex (3,7,9),true,(98663/1000000)⟩, ⟨areaIndex (4,5,8),false,(150847/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 43,[17, 19, 155],⟨areaIndex (0,5,7),true,(6908/15625)⟩⟩, .regular ⟨.polynomial 44,[6, 175, 170],⟨areaIndex (1,2,3),true,(118153/250000)⟩⟩,
   .regular ⟨.polynomial 63,[176, 39, 12],⟨areaIndex (1,3,9),true,(234623/500000)⟩⟩, .regular ⟨.polynomial 45,[16, 23, 158],⟨areaIndex (1,5,7),true,(592163/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[16, 53, 159],⟨areaIndex (2,5,7),true,(55389/125000)⟩⟩, .regular ⟨.polynomial 64,[3, 40, 29, 6, 95],⟨areaIndex (1,2,4),true,(122061/250000)⟩⟩,
   .regular ⟨.polynomial 65,[4, 35, 153, 28, 154],⟨areaIndex (2,3,9),true,(20451/200000)⟩⟩, .regular ⟨.polynomial 47,[197, 13, 188, 182, 158],⟨areaIndex (1,3,8),true,(164519/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[184, 177, 182, 9, 157],⟨areaIndex (3,4,7),true,(225551/1000000)⟩⟩, .regular ⟨.polynomial 7,[10, 168, 149, 101, 99],⟨areaIndex (3,4,9),true,(492567/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[179, 169, 3, 134, 100],⟨areaIndex (3,7,9),true,(24997/250000)⟩⟩, .regular ⟨.polynomial 49,[34, 36, 150, 103, 12],⟨areaIndex (4,5,9),false,(86293/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(86293/250000)⟩, ⟨areaIndex (3,7,9),true,(24997/250000)⟩, ⟨areaIndex (3,4,9),true,(492567/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(225551/1000000)⟩, ⟨areaIndex (1,3,8),true,(164519/1000000)⟩, ⟨areaIndex (2,3,9),true,(20451/200000)⟩,
   ⟨areaIndex (1,2,4),true,(122061/250000)⟩, ⟨areaIndex (2,5,7),true,(55389/125000)⟩, ⟨areaIndex (1,5,7),true,(592163/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(234623/500000)⟩, ⟨areaIndex (1,2,3),true,(118153/250000)⟩, ⟨areaIndex (0,5,7),true,(6908/15625)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 66,[200, 182, 12, 36, 157],⟨areaIndex (0,2,5),true,(45377/125000)⟩⟩, .regular ⟨.polynomial 50,[37, 172, 188, 53, 103],⟨areaIndex (1,5,9),true,(628313/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[45, 170, 179, 48, 16],⟨areaIndex (2,8,9),true,(38367/200000)⟩⟩, .regular ⟨.polynomial 52,[22, 168, 21, 171, 24],⟨areaIndex (4,5,8),true,(56033/500000)⟩⟩,
   .regular ⟨.polynomial 67,[63, 169, 172, 171, 27],⟨areaIndex (7,8,9),true,(62609/500000)⟩⟩, .regular ⟨.polynomial 17,[12, 198, 172, 202, 29, 145, 168],⟨areaIndex (2,7,8),true,(154419/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[22, 10, 173, 194, 2, 192, 163],⟨areaIndex (4,7,8),true,(28089/250000)⟩⟩, .regular ⟨.polynomial 53,[204, 32, 50, 207, 200, 43, 164],⟨areaIndex (0,2,8),true,(29039/100000)⟩⟩,
   .regular ⟨.polynomial 54,[19, 185, 175, 204, 39, 55, 35],⟨areaIndex (0,5,8),true,(252591/1000000)⟩⟩, .regular ⟨.polynomial 55,[145, 186, 176, 22, 179, 56, 36],⟨areaIndex (3,5,8),true,(251821/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[16, 181, 51, 197, 199, 183, 112],⟨areaIndex (1,4,9),true,(719787/1000000)⟩⟩, .regular ⟨.polynomial 69,[208, 7, 23, 188, 10, 30, 113],⟨areaIndex (0,4,8),true,(141/625)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(141/625)⟩, ⟨areaIndex (1,4,9),true,(719787/1000000)⟩, ⟨areaIndex (3,5,8),true,(251821/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(252591/1000000)⟩, ⟨areaIndex (0,2,8),true,(29039/100000)⟩, ⟨areaIndex (4,7,8),true,(28089/250000)⟩,
   ⟨areaIndex (2,7,8),true,(154419/1000000)⟩, ⟨areaIndex (7,8,9),true,(62609/500000)⟩, ⟨areaIndex (4,5,8),true,(56033/500000)⟩,
   ⟨areaIndex (2,8,9),true,(38367/200000)⟩, ⟨areaIndex (1,5,9),true,(628313/1000000)⟩, ⟨areaIndex (0,2,5),true,(45377/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 58,[22, 180, 21, 189, 171, 26, 27],⟨areaIndex (2,3,9),true,(3621/31250)⟩⟩, .regular ⟨.polynomial 23,[195, 181, 184, 190, 165, 36, 27],⟨areaIndex (2,5,9),true,(158969/500000)⟩⟩,
   .regular ⟨.polynomial 70,[195, 182, 15, 191, 1, 7, 28],⟨areaIndex (2,7,9),true,(1547/15625)⟩⟩, .regular ⟨.polynomial 71,[217, 183, 208, 4, 41, 17, 177],⟨areaIndex (1,3,8),true,(171627/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[29, 183, 193, 152, 59, 32, 46],⟨areaIndex (3,4,8),true,(248241/1000000)⟩⟩, .regular ⟨.polynomial 72,[30, 182, 58, 7, 169, 40, 54],⟨areaIndex (2,5,8),true,(25893/125000)⟩⟩,
   .regular ⟨.polynomial 24,[28, 56, 199, 16, 204, 4, 123],⟨areaIndex (1,2,7),true,(74897/250000)⟩⟩, .regular ⟨.polynomial 73,[32, 186, 192, 13, 66, 189, 121],⟨areaIndex (4,7,8),true,(113011/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[30, 58, 207, 5, 56, 21, 122],⟨areaIndex (1,7,9),true,(14881/50000)⟩⟩, .regular ⟨.polynomial 60,[209, 186, 208, 189, 125, 109, 42],⟨areaIndex (1,4,5),true,(38713/250000)⟩⟩,
   .regular ⟨.polynomial 26,[35, 187, 204, 190, 126, 165, 43],⟨areaIndex (2,4,5),true,(243063/1000000)⟩⟩, .regular ⟨.polynomial 26,[36, 188, 205, 191, 127, 166, 58],⟨areaIndex (3,8,9),true,(326219/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(326219/1000000)⟩, ⟨areaIndex (2,4,5),true,(243063/1000000)⟩, ⟨areaIndex (1,4,5),true,(38713/250000)⟩,
   ⟨areaIndex (1,7,9),true,(14881/50000)⟩, ⟨areaIndex (4,7,8),true,(113011/1000000)⟩, ⟨areaIndex (1,2,7),true,(74897/250000)⟩,
   ⟨areaIndex (2,5,8),true,(25893/125000)⟩, ⟨areaIndex (3,4,8),true,(248241/1000000)⟩, ⟨areaIndex (1,3,8),true,(171627/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(1547/15625)⟩, ⟨areaIndex (2,5,9),true,(158969/500000)⟩, ⟨areaIndex (2,3,9),true,(3621/31250)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 74,[217, 12, 7],⟨areaIndex (0,3,4),true,(566841/1000000)⟩⟩, .regular ⟨.polynomial 28,[6, 211, 206],⟨areaIndex (1,2,3),true,(121397/250000)⟩⟩,
   .regular ⟨.polynomial 75,[185, 181, 67],⟨areaIndex (1,2,4),false,(646417/1000000)⟩⟩, .regular ⟨.polynomial 30,[208, 21, 197],⟨areaIndex (2,3,8),true,(340419/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[205, 22, 8],⟨areaIndex (2,4,7),true,(36043/100000)⟩⟩, .regular ⟨.polynomial 31,[206, 26, 197],⟨areaIndex (2,4,9),true,(75567/200000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 24, 197],⟨areaIndex (2,5,7),true,(454563/1000000)⟩⟩, .regular ⟨.polynomial 33,[27, 199, 196],⟨areaIndex (4,5,9),true,(149033/500000)⟩⟩,
   .regular ⟨.polynomial 34,[199, 197, 27],⟨areaIndex (5,7,9),true,(155609/500000)⟩⟩, .regular ⟨.polynomial 36,[1],⟨areaIndex (3,4,9),false,(281157/500000)⟩⟩,
   .regular ⟨.polynomial 38,[8],⟨areaIndex (1,2,5),true,(121397/250000)⟩⟩, .regular ⟨.polynomial 40,[48],⟨areaIndex (2,4,5),false,(58009/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(58009/200000)⟩, ⟨areaIndex (1,2,5),true,(121397/250000)⟩, ⟨areaIndex (3,4,9),false,(281157/500000)⟩,
   ⟨areaIndex (5,7,9),true,(155609/500000)⟩, ⟨areaIndex (4,5,9),true,(149033/500000)⟩, ⟨areaIndex (2,5,7),true,(454563/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(75567/200000)⟩, ⟨areaIndex (2,4,7),true,(36043/100000)⟩, ⟨areaIndex (2,3,8),true,(340419/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(646417/1000000)⟩, ⟨areaIndex (1,2,3),true,(121397/250000)⟩, ⟨areaIndex (0,3,4),true,(566841/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 40,[13],⟨areaIndex (2,3,4),false,(756937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[200, 27, 28, 230, 65, 223, 45],⟨areaIndex (1,7,8),true,(172867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[199, 219, 224, 19, 64, 30, 231],⟨areaIndex (0,7,8),true,(128187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[200, 220, 225, 20, 4, 141],⟨areaIndex (2,5,7),false,(10997/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[3, 43, 11, 221, 243, 242, 241],⟨areaIndex (0,1,7),true,(39459/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,4, false⟩,[4, 44, 12, 222, 4],⟨areaIndex (2,4,7),false,(219193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[5, 25, 219, 14, 7, 229, 20],⟨areaIndex (1,5,8),true,(86359/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[6, 26, 220, 15, 7, 147],⟨areaIndex (4,5,8),false,(144409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[146, 180, 13, 225, 31, 215],⟨areaIndex (3,7,9),true,(103827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,3,9, false⟩,[196, 213, 42, 222, 197, 11],⟨areaIndex (3,8,9),false,(39237/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[151, 13, 1, 182, 20, 11, 235],⟨areaIndex (1,2,7),true,(61067/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,9, true⟩,[1, 42, 2, 217, 199, 190],⟨areaIndex (2,7,9),false,(105831/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,7,9),false,(105831/500000)⟩, ⟨areaIndex (1,2,7),true,(61067/200000)⟩, ⟨areaIndex (3,8,9),false,(39237/100000)⟩,
   ⟨areaIndex (3,7,9),true,(103827/1000000)⟩, ⟨areaIndex (4,5,8),false,(144409/1000000)⟩, ⟨areaIndex (1,5,8),true,(86359/250000)⟩,
   ⟨areaIndex (2,4,7),false,(219193/500000)⟩, ⟨areaIndex (0,1,7),true,(39459/250000)⟩, ⟨areaIndex (2,5,7),false,(10997/20000)⟩,
   ⟨areaIndex (0,7,8),true,(128187/1000000)⟩, ⟨areaIndex (1,7,8),true,(172867/1000000)⟩, ⟨areaIndex (2,3,4),false,(756937/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,3,9, false⟩,[2, 43, 3, 218, 2],⟨areaIndex (3,7,9),false,(21769/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[3, 44, 4, 219, 222, 45, 17],⟨areaIndex (4,5,7),true,(2933/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,4, false⟩,[50, 215, 218, 46, 28, 205],⟨areaIndex (1,4,8),false,(181099/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, true⟩,[51, 216, 219, 47, 155, 17],⟨areaIndex (3,4,8),false,(304133/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[222, 32],⟨areaIndex (2,3,4),true,(712861/1000000)⟩⟩, .regular ⟨.polynomial 43,[44, 14, 220],⟨areaIndex (0,5,7),true,(236889/500000)⟩⟩,
   .regular ⟨.polynomial 44,[7, 240, 235],⟨areaIndex (1,2,3),true,(98267/200000)⟩⟩, .regular ⟨.polynomial 63,[241, 34, 10],⟨areaIndex (1,3,9),true,(494447/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[13, 18, 223],⟨areaIndex (1,5,7),true,(611303/1000000)⟩⟩, .regular ⟨.polynomial 64,[2, 34, 22, 4, 159],⟨areaIndex (1,2,4),true,(12833/25000)⟩⟩,
   .regular ⟨.polynomial 76,[23, 28, 247, 35, 31],⟨areaIndex (2,5,9),true,(159399/500000)⟩⟩, .regular ⟨.polynomial 5,[247, 240, 245, 6, 220],⟨areaIndex (3,4,7),true,(113001/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(113001/500000)⟩, ⟨areaIndex (2,5,9),true,(159399/500000)⟩, ⟨areaIndex (1,2,4),true,(12833/25000)⟩,
   ⟨areaIndex (1,5,7),true,(611303/1000000)⟩, ⟨areaIndex (1,3,9),true,(494447/1000000)⟩, ⟨areaIndex (1,2,3),true,(98267/200000)⟩,
   ⟨areaIndex (0,5,7),true,(236889/500000)⟩, ⟨areaIndex (2,3,4),true,(712861/1000000)⟩, ⟨areaIndex (3,4,8),false,(304133/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(181099/500000)⟩, ⟨areaIndex (4,5,7),true,(2933/20000)⟩, ⟨areaIndex (3,7,9),false,(21769/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 49,[24, 26, 211, 164, 7],⟨areaIndex (4,5,9),false,(8429/25000)⟩⟩, .regular ⟨.polynomial 49,[8, 29, 25, 27, 212],⟨areaIndex (3,4,5),true,(106359/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[27, 30, 40, 3, 26],⟨areaIndex (1,5,9),true,(669219/1000000)⟩⟩, .regular ⟨.polynomial 51,[35, 231, 240, 39, 11],⟨areaIndex (2,8,9),true,(203849/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[47, 229, 54, 232, 18],⟨areaIndex (4,5,8),true,(4741/40000)⟩⟩, .regular ⟨.polynomial 67,[45, 230, 233, 232, 21],⟨areaIndex (7,8,9),true,(132671/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 50, 233, 254, 1, 252, 223],⟨areaIndex (4,7,8),true,(1794/15625)⟩⟩, .regular ⟨.polynomial 78,[264, 45, 14, 267, 42, 32, 224],⟨areaIndex (0,2,4),true,(470191/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[14, 245, 235, 0, 29, 45, 26],⟨areaIndex (0,5,8),true,(8479/31250)⟩⟩, .regular ⟨.polynomial 55,[205, 246, 236, 16, 239, 46, 27],⟨areaIndex (3,5,8),true,(128519/500000)⟩⟩,
   .regular ⟨.polynomial 57,[15, 5, 257, 247, 35, 53, 172],⟨areaIndex (1,4,8),true,(140759/500000)⟩⟩, .regular ⟨.polynomial 58,[16, 239, 15, 248, 230, 19, 20],⟨areaIndex (2,3,9),true,(134359/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,9),true,(134359/1000000)⟩, ⟨areaIndex (1,4,8),true,(140759/500000)⟩, ⟨areaIndex (3,5,8),true,(128519/500000)⟩,
   ⟨areaIndex (0,5,8),true,(8479/31250)⟩, ⟨areaIndex (0,2,4),true,(470191/1000000)⟩, ⟨areaIndex (4,7,8),true,(1794/15625)⟩,
   ⟨areaIndex (7,8,9),true,(132671/1000000)⟩, ⟨areaIndex (4,5,8),true,(4741/40000)⟩, ⟨areaIndex (2,8,9),true,(203849/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(669219/1000000)⟩, ⟨areaIndex (3,4,5),true,(106359/1000000)⟩, ⟨areaIndex (4,5,9),false,(8429/25000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 23,[254, 240, 243, 249, 224, 28, 20],⟨areaIndex (2,5,9),true,(83203/250000)⟩⟩, .regular ⟨.polynomial 59,[20, 240, 250, 209, 45, 23, 33],⟨areaIndex (3,4,8),true,(254613/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[21, 239, 44, 4, 226, 30, 40],⟨areaIndex (2,5,8),true,(54921/250000)⟩⟩, .regular ⟨.polynomial 24,[20, 42, 256, 12, 261, 2, 180],⟨areaIndex (1,2,7),true,(320703/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[18, 10, 46, 38, 265, 9, 231],⟨areaIndex (2,7,8),true,(41127/250000)⟩⟩, .regular ⟨.polynomial 73,[24, 244, 15, 0, 54, 247, 179],⟨areaIndex (4,7,8),true,(117307/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[25, 45, 182, 30, 42, 29, 180],⟨areaIndex (4,7,9),true,(37521/250000)⟩⟩, .regular ⟨.polynomial 81,[21, 244, 57, 15, 44, 247, 43],⟨areaIndex (1,8,9),true,(214561/500000)⟩⟩,
   .regular ⟨.polynomial 60,[268, 245, 267, 248, 184, 168, 34],⟨areaIndex (1,4,5),true,(156329/1000000)⟩⟩, .regular ⟨.polynomial 26,[185, 224, 45, 35, 263, 249, 28],⟨areaIndex (5,8,9),false,(29301/250000)⟩⟩,
   .regular ⟨.polynomial 26,[29, 247, 264, 250, 186, 225, 36],⟨areaIndex (2,4,5),true,(246071/1000000)⟩⟩, .regular ⟨.polynomial 28,[7, 269, 264],⟨areaIndex (1,2,3),true,(506703/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(506703/1000000)⟩, ⟨areaIndex (2,4,5),true,(246071/1000000)⟩, ⟨areaIndex (5,8,9),false,(29301/250000)⟩,
   ⟨areaIndex (1,4,5),true,(156329/1000000)⟩, ⟨areaIndex (1,8,9),true,(214561/500000)⟩, ⟨areaIndex (4,7,9),true,(37521/250000)⟩,
   ⟨areaIndex (4,7,8),true,(117307/1000000)⟩, ⟨areaIndex (2,7,8),true,(41127/250000)⟩, ⟨areaIndex (1,2,7),true,(320703/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(54921/250000)⟩, ⟨areaIndex (3,4,8),true,(254613/1000000)⟩, ⟨areaIndex (2,5,9),true,(83203/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 75,[243, 239, 54],⟨areaIndex (1,2,4),false,(79939/125000)⟩⟩, .regular ⟨.polynomial 82,[14, 240, 253],⟨areaIndex (1,8,9),false,(501401/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[15, 6, 254],⟨areaIndex (1,4,9),true,(20091/25000)⟩⟩, .regular ⟨.polynomial 30,[268, 10, 257],⟨areaIndex (2,3,8),true,(87627/250000)⟩⟩,
   .regular ⟨.polynomial 61,[265, 11, 10],⟨areaIndex (2,4,7),true,(74963/200000)⟩⟩, .regular ⟨.polynomial 31,[266, 25, 257],⟨areaIndex (2,4,9),true,(389849/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[15, 13, 257],⟨areaIndex (2,5,7),true,(59649/125000)⟩⟩, .regular ⟨.polynomial 33,[26, 259, 256],⟨areaIndex (4,5,9),true,(12181/40000)⟩⟩,
   .regular ⟨.polynomial 34,[259, 257, 26],⟨areaIndex (5,7,9),true,(318671/1000000)⟩⟩, .regular ⟨.polynomial 36,[1],⟨areaIndex (3,4,9),false,(111171/200000)⟩⟩,
   .regular ⟨.polynomial 37,[32],⟨areaIndex (3,5,9),false,(754021/1000000)⟩⟩, .regular ⟨.polynomial 38,[11],⟨areaIndex (1,2,5),true,(506703/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(506703/1000000)⟩, ⟨areaIndex (3,5,9),false,(754021/1000000)⟩, ⟨areaIndex (3,4,9),false,(111171/200000)⟩,
   ⟨areaIndex (5,7,9),true,(318671/1000000)⟩, ⟨areaIndex (4,5,9),true,(12181/40000)⟩, ⟨areaIndex (2,5,7),true,(59649/125000)⟩,
   ⟨areaIndex (2,4,9),true,(389849/1000000)⟩, ⟨areaIndex (2,4,7),true,(74963/200000)⟩, ⟨areaIndex (2,3,8),true,(87627/250000)⟩,
   ⟨areaIndex (1,4,9),true,(20091/25000)⟩, ⟨areaIndex (1,8,9),false,(501401/1000000)⟩, ⟨areaIndex (1,2,4),false,(79939/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 39,[34],⟨areaIndex (2,3,5),false,(893641/1000000)⟩⟩, .regular ⟨.polynomial 40,[44],⟨areaIndex (2,4,5),false,(287139/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[15],⟨areaIndex (2,3,4),false,(753929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[262, 29, 30, 292, 58, 285, 42],⟨areaIndex (1,7,8),true,(176347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[261, 281, 286, 24, 4, 3],⟨areaIndex (2,5,7),false,(537361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[2, 41, 12, 282, 3, 205],⟨areaIndex (4,5,7),false,(38337/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[3, 28, 279, 14, 6, 289, 21],⟨areaIndex (1,5,8),true,(178459/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[4, 29, 280, 15, 4],⟨areaIndex (2,3,8),false,(101579/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[5, 30, 281, 16, 6, 208],⟨areaIndex (4,5,8),false,(111/800)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[8, 241, 14, 286, 6, 22],⟨areaIndex (2,4,7),false,(434129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[9, 242, 15, 287, 34, 277],⟨areaIndex (3,7,9),true,(110669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[10, 37, 32, 19, 310, 309, 307],⟨areaIndex (0,1,8),true,(124501/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(124501/1000000)⟩, ⟨areaIndex (3,7,9),true,(110669/1000000)⟩, ⟨areaIndex (2,4,7),false,(434129/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(111/800)⟩, ⟨areaIndex (2,3,8),false,(101579/250000)⟩, ⟨areaIndex (1,5,8),true,(178459/500000)⟩,
   ⟨areaIndex (4,5,7),false,(38337/200000)⟩, ⟨areaIndex (2,5,7),false,(537361/1000000)⟩, ⟨areaIndex (1,7,8),true,(176347/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(753929/1000000)⟩, ⟨areaIndex (2,4,5),false,(287139/1000000)⟩, ⟨areaIndex (2,3,5),false,(893641/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,4,9, true⟩,[4, 278, 31, 289, 18, 14, 276],⟨areaIndex (4,7,9),false,(190883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,5,9, true⟩,[5, 279, 32, 290, 36, 14, 27],⟨areaIndex (5,7,9),false,(179751/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,3,9, false⟩,[261, 278, 46, 287, 262, 16],⟨areaIndex (3,8,9),false,(194249/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[10, 278, 34, 36, 58, 49, 51],⟨areaIndex (3,4,8),true,(260237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[17, 19, 5, 248, 28, 16, 301],⟨areaIndex (1,2,7),true,(164281/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[18, 20, 6, 249, 217, 19],⟨areaIndex (3,4,7),false,(263771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,8, true⟩,[3, 48, 7, 284, 26, 50],⟨areaIndex (2,7,8),true,(33699/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[4, 49, 8, 285, 53, 50, 23],⟨areaIndex (4,5,7),true,(78631/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,4, false⟩,[55, 281, 284, 51, 35, 271],⟨areaIndex (1,4,8),false,(349583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, true⟩,[56, 282, 285, 52, 221, 23],⟨areaIndex (3,4,8),false,(147551/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,4,7, false⟩,[57, 283, 286, 53, 16, 9],⟨areaIndex (4,7,8),false,(13853/100000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[9, 53, 284, 286, 3, 27],⟨areaIndex (4,5,8),true,(5973/50000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(5973/50000)⟩, ⟨areaIndex (4,7,8),false,(13853/100000)⟩, ⟨areaIndex (3,4,8),false,(147551/500000)⟩,
   ⟨areaIndex (1,4,8),false,(349583/1000000)⟩, ⟨areaIndex (4,5,7),true,(78631/500000)⟩, ⟨areaIndex (2,7,8),true,(33699/200000)⟩,
   ⟨areaIndex (3,4,7),false,(263771/1000000)⟩, ⟨areaIndex (1,2,7),true,(164281/500000)⟩, ⟨areaIndex (3,4,8),true,(260237/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(194249/500000)⟩, ⟨areaIndex (5,7,9),false,(179751/500000)⟩, ⟨areaIndex (4,7,9),false,(190883/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 42,[290, 42],⟨areaIndex (2,3,4),true,(717157/1000000)⟩⟩, .regular ⟨.polynomial 44,[8, 307, 302],⟨areaIndex (1,2,3),true,(257281/500000)⟩⟩,
   .regular ⟨.polynomial 45,[19, 22, 289],⟨areaIndex (1,5,7),true,(125253/200000)⟩⟩, .regular ⟨.polynomial 83,[24, 300, 11],⟨areaIndex (2,3,8),false,(100173/250000)⟩⟩,
   .regular ⟨.polynomial 84,[305, 9, 294],⟨areaIndex (2,3,8),true,(70899/200000)⟩⟩, .regular ⟨.polynomial 85,[302, 10, 47],⟨areaIndex (2,4,7),true,(189401/500000)⟩⟩,
   .regular ⟨.polynomial 86,[296, 19, 60],⟨areaIndex (3,8,9),true,(16817/50000)⟩⟩, .regular ⟨.polynomial 1,[7, 295, 292],⟨areaIndex (4,5,9),true,(15273/50000)⟩⟩,
   .regular ⟨.polynomial 64,[6, 45, 32, 7, 31],⟨areaIndex (1,2,4),true,(548323/1000000)⟩⟩, .regular ⟨.polynomial 76,[33, 39, 318, 46, 44],⟨areaIndex (2,5,9),true,(10771/31250)⟩⟩,
   .regular ⟨.polynomial 5,[318, 311, 316, 9, 16],⟨areaIndex (1,2,3),true,(20583/40000)⟩⟩, .regular ⟨.polynomial 5,[292, 17, 317, 10, 319],⟨areaIndex (2,3,7),false,(122929/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(122929/1000000)⟩, ⟨areaIndex (1,2,3),true,(20583/40000)⟩, ⟨areaIndex (2,5,9),true,(10771/31250)⟩,
   ⟨areaIndex (1,2,4),true,(548323/1000000)⟩, ⟨areaIndex (4,5,9),true,(15273/50000)⟩, ⟨areaIndex (3,8,9),true,(16817/50000)⟩,
   ⟨areaIndex (2,4,7),true,(189401/500000)⟩, ⟨areaIndex (2,3,8),true,(70899/200000)⟩, ⟨areaIndex (2,3,8),false,(100173/250000)⟩,
   ⟨areaIndex (1,5,7),true,(125253/200000)⟩, ⟨areaIndex (1,2,3),true,(257281/500000)⟩, ⟨areaIndex (2,3,4),true,(717157/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 87,[11, 302, 313, 20, 8],⟨areaIndex (3,4,7),true,(226851/1000000)⟩⟩, .regular ⟨.polynomial 88,[4, 5, 52, 43, 288],⟨areaIndex (2,4,5),true,(52159/200000)⟩⟩,
   .regular ⟨.polynomial 88,[289, 36, 53, 44, 6],⟨areaIndex (1,2,4),false,(124773/200000)⟩⟩, .regular ⟨.polynomial 49,[14, 7, 37, 41, 286],⟨areaIndex (3,4,5),true,(128051/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[0, 57, 3, 8, 42],⟨areaIndex (4,5,7),true,(39809/250000)⟩⟩, .regular ⟨.polynomial 77,[41, 9, 56, 7, 39],⟨areaIndex (1,5,9),true,(145337/200000)⟩⟩,
   .regular ⟨.polynomial 90,[319, 60, 12, 308, 24],⟨areaIndex (2,7,8),true,(174917/1000000)⟩⟩, .regular ⟨.polynomial 91,[13, 306, 0, 2, 38],⟨areaIndex (4,7,8),true,(117391/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[7, 307, 310, 3, 21],⟨areaIndex (3,5,7),true,(259193/1000000)⟩⟩, .regular ⟨.polynomial 51,[16, 309, 318, 14, 23],⟨areaIndex (2,8,9),true,(217713/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[30, 307, 72, 310, 31],⟨areaIndex (4,5,8),true,(123827/1000000)⟩⟩, .regular ⟨.polynomial 67,[3, 308, 311, 310, 38],⟨areaIndex (7,8,9),true,(70509/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(70509/500000)⟩, ⟨areaIndex (4,5,8),true,(123827/1000000)⟩, ⟨areaIndex (2,8,9),true,(217713/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(259193/1000000)⟩, ⟨areaIndex (4,7,8),true,(117391/1000000)⟩, ⟨areaIndex (2,7,8),true,(174917/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(145337/200000)⟩, ⟨areaIndex (4,5,7),true,(39809/250000)⟩, ⟨areaIndex (3,4,5),true,(128051/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(124773/200000)⟩, ⟨areaIndex (2,4,5),true,(52159/200000)⟩, ⟨areaIndex (3,4,7),true,(226851/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 93,[333, 16, 6, 54, 299],⟨areaIndex (2,5,9),true,(17793/50000)⟩⟩, .regular ⟨.polynomial 94,[44, 301, 52, 14, 0, 331, 332],⟨areaIndex (2,7,9),false,(201689/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[244, 49, 53, 15, 8, 327, 23],⟨areaIndex (2,3,9),false,(17147/62500)⟩⟩, .regular ⟨.polynomial 96,[10, 22, 314, 26, 42, 15, 50],⟨areaIndex (4,7,8),true,(118713/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[7, 325, 315, 27, 318, 14, 42],⟨areaIndex (3,5,8),true,(265023/1000000)⟩⟩, .regular ⟨.polynomial 97,[56, 28, 4, 16, 3, 253, 48],⟨areaIndex (3,4,9),true,(128269/250000)⟩⟩,
   .regular ⟨.polynomial 98,[54, 318, 12, 327, 339, 7, 33],⟨areaIndex (2,5,9),true,(361061/1000000)⟩⟩, .regular ⟨.polynomial 71,[353, 319, 344, 64, 43, 1, 313],⟨areaIndex (1,3,8),true,(184989/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[31, 317, 62, 3, 5, 47, 58],⟨areaIndex (2,5,8),true,(118689/500000)⟩⟩, .regular ⟨.polynomial 24,[22, 60, 334, 15, 339, 2, 58],⟨areaIndex (1,2,7),true,(70327/200000)⟩⟩,
   .regular ⟨.polynomial 99,[340, 319, 324, 16, 2, 61, 59],⟨areaIndex (1,7,8),true,(2241/12500)⟩⟩, .regular ⟨.polynomial 79,[26, 11, 65, 0, 344, 7, 310],⟨areaIndex (2,7,8),true,(90337/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(90337/500000)⟩, ⟨areaIndex (1,7,8),true,(2241/12500)⟩, ⟨areaIndex (1,2,7),true,(70327/200000)⟩,
   ⟨areaIndex (2,5,8),true,(118689/500000)⟩, ⟨areaIndex (1,3,8),true,(184989/1000000)⟩, ⟨areaIndex (2,5,9),true,(361061/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(128269/250000)⟩, ⟨areaIndex (3,5,8),true,(265023/1000000)⟩, ⟨areaIndex (4,7,8),true,(118713/1000000)⟩,
   ⟨areaIndex (2,3,9),false,(17147/62500)⟩, ⟨areaIndex (2,7,9),false,(201689/1000000)⟩, ⟨areaIndex (2,5,9),true,(17793/50000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 81,[27, 321, 75, 14, 60, 324, 70],⟨areaIndex (2,4,5),true,(131783/500000)⟩⟩, .regular ⟨.polynomial 81,[59, 71, 28, 322, 61, 325, 15],⟨areaIndex (1,4,5),false,(210619/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 344, 339],⟨areaIndex (1,2,3),true,(107527/200000)⟩⟩, .regular ⟨.polynomial 100,[24, 1, 2],⟨areaIndex (1,2,5),false,(285459/500000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 4, 327],⟨areaIndex (2,5,7),true,(127763/250000)⟩⟩, .regular ⟨.polynomial 38,[2],⟨areaIndex (1,2,5),true,(107527/200000)⟩⟩,
   .regular ⟨.polynomial 38,[2],⟨areaIndex (1,2,3),false,(285459/500000)⟩⟩, .regular ⟨.polynomial 39,[27],⟨areaIndex (2,3,5),false,(871949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[1, 345, 350, 10, 2, 0],⟨areaIndex (2,5,7),false,(250149/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(250149/500000)⟩, ⟨areaIndex (2,3,5),false,(871949/1000000)⟩, ⟨areaIndex (1,2,3),false,(285459/500000)⟩,
   ⟨areaIndex (1,2,5),true,(107527/200000)⟩, ⟨areaIndex (2,5,7),true,(127763/250000)⟩, ⟨areaIndex (1,2,5),false,(285459/500000)⟩,
   ⟨areaIndex (1,2,3),true,(107527/200000)⟩, ⟨areaIndex (1,4,5),false,(210619/1000000)⟩, ⟨areaIndex (2,4,5),true,(131783/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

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
  exact false_of_endpoints (l := 4) (u := 0)
    (index := areaIndex (2,5,7)) (low := (127763/250000))
    (high := (250149/500000)) hb26
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmmmmStage2
