module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmppmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmppmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((30921/250000),(621621/1000000)), ((53063/500000),(510939/1000000)), ((347/500),(856753/1000000)), ((106919/250000),(2377/3125)), ((347/500),(856753/1000000)), ((8081/15625),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((174009/500000),(89261/125000)), ((54397/100000),(425457/500000)), ((107161/1000000),(484747/1000000)), ((42703/125000),(420357/500000)), ((107913/125000),(1)), ((24751/200000),(469061/1000000))]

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
   Bracket.fact (2,4,7) true, Bracket.fact (3,5,7) false, Bracket.fact (1,4,7) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true,
   Bracket.fact (1,5,7) false, Bracket.fact (4,7,9) true, Bracket.fact (1,5,8) false,
   Bracket.fact (5,7,9) false, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(2845079557/12500000000)⟩, ⟨areaIndex (3,4,5),false,(139875561881/250000000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (2,4,5),false,(856753/1000000)⟩, ⟨areaIndex (2,3,9),false,(19488681/100000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (1,8,9),false,(751364299611/1000000000000)⟩, ⟨areaIndex (1,5,9),false,(471826783843/500000000000)⟩, ⟨areaIndex (1,4,9),false,(82112165313/100000000000)⟩,
   ⟨areaIndex (1,4,5),false,(856753/1000000)⟩, ⟨areaIndex (1,3,9),false,(56929494249/100000000000)⟩, ⟨areaIndex (1,3,5),false,(380702219/390625000)⟩,
   ⟨areaIndex (1,2,9),false,(352089851247/1000000000000)⟩, ⟨areaIndex (1,2,5),false,(750627/1000000)⟩, ⟨areaIndex (1,2,4),false,(750627/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(1784240379/3125000000)⟩, ⟨areaIndex (0,5,9),false,(219079/250000)⟩, ⟨areaIndex (0,4,9),false,(438133363/500000000)⟩,
   ⟨areaIndex (0,4,5),false,(187696590487/250000000000)⟩, ⟨areaIndex (0,3,9),false,(127377/200000)⟩, ⟨areaIndex (0,3,5),false,(219079/250000)⟩,
   ⟨areaIndex (0,3,4),false,(41584097/62500000)⟩, ⟨areaIndex (0,2,9),false,(12893609/25000000)⟩, ⟨areaIndex (0,2,5),false,(187696590487/250000000000)⟩,
   ⟨areaIndex (0,2,4),false,(856753/1000000)⟩, ⟨areaIndex (0,2,3),false,(740725945307/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(3783940109/6250000000)⟩,
   ⟨areaIndex (0,1,8),false,(213157019559/500000000000)⟩, ⟨areaIndex (0,1,5),false,(111936005181/250000000000)⟩, ⟨areaIndex (0,1,4),false,(362952122247/500000000000)⟩,
   ⟨areaIndex (0,1,2),false,(466605506367/1000000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(110124438119/250000000000)⟩,
   ⟨areaIndex (2,3,4),true,(143247/1000000)⟩, ⟨areaIndex (1,5,9),true,(49093759221/200000000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,5),true,(117862717997/250000000000)⟩, ⟨areaIndex (1,3,4),true,(706315747/3125000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(183061/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(54066593027/125000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(6676635371/62500000000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(20915903/62500000)⟩,
   ⟨areaIndex (0,1,9),true,(53392213441/500000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (2845079557/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (139875561881/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (153/500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (856753/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (19488681/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (153/500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (751364299611/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (471826783843/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (82112165313/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (856753/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (56929494249/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (380702219/390625000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (352089851247/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (750627/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (750627/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (1784240379/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (219079/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (438133363/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (187696590487/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (127377/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (219079/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (41584097/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (12893609/25000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (187696590487/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (856753/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (740725945307/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (3783940109/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (213157019559/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (111936005181/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (362952122247/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (466605506367/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (110124438119/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (143247/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (49093759221/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (117862717997/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (706315747/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (183061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (54066593027/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (6676635371/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (347/500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (20915903/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (53392213441/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 4 0 3 5 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 3 5 0 1 4 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 3 5 1 4 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 5 8 0 2 4 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 8 0 2 3 4

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,1,4,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,4,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,4,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,4,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (1,5,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (2,4,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (2,5,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (3,4,5,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((175249/200000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,4,5) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,5,7) 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨4,1,5,7,8⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 2 5 0 1 4 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 5 0 3 4 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 3 7 0 2 4 5

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,5,7,8)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (0,3,5) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 5 7 2 3 4 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (4,5,9) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (4,5,7,9)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (0,4,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (1,4,8) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨3,2,4,8,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def terms48 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((175249/200000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation50 : Relation := .six 2 3 1 4 5 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 2 5 1 3 4 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 3 7 1 2 4 5

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 7 8 2 3 4 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (4,7,8,9)

def clause54 : Clause := [(relation54.index facts true).getD []]

def terms55 : SignedPoly := [((1),[(1,3,8),(3,8,9)]), ((-1023/1000),[(1,3,8)]), ((-1023/1000),[(1,8,9)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation56 : Relation := .plucker ⟨0,1,2,3,4⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 2 5 0 4 8 9

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 7 9 1 2 4 5

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,3,5,8)

def clause59 : Clause := [(relation59.index facts true).getD []]

def terms60 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms61 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hbox hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   clause48_holds S hbox hs,
   clause49_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   clause60_holds S hbox hs,
   clause61_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[29, 60, 49],⟨areaIndex (0,1,7),false,(107981/200000)⟩⟩, .regular ⟨.polynomial 1,[25, 61, 42],⟨areaIndex (0,2,7),false,(670753/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 41, 38],⟨areaIndex (4,5,7),false,(373503/1000000)⟩⟩, .regular ⟨.polynomial 3,[72, 53, 70, 57, 32],⟨areaIndex (1,2,5),true,(22473/200000)⟩⟩,
   .regular ⟨.polynomial 4,[68, 47, 67, 49, 29],⟨areaIndex (2,4,9),true,(6737/62500)⟩⟩, .regular ⟨.polynomial 5,[59, 48, 58, 50, 7],⟨areaIndex (1,2,3),true,(24793/250000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 43, 58, 49, 11],⟨areaIndex (1,3,9),true,(98833/1000000)⟩⟩, .regular ⟨.polynomial 7,[71, 56, 67, 61, 36],⟨areaIndex (2,4,7),true,(22473/200000)⟩⟩,
   .regular ⟨.polynomial 8,[69, 57, 68, 58, 37],⟨areaIndex (4,5,7),true,(7791/62500)⟩⟩, .regular ⟨.polynomial 9,[71, 1, 45, 73, 66, 54, 12],⟨areaIndex (0,3,7),true,(39643/250000)⟩⟩,
   .regular ⟨.polynomial 10,[78, 46, 59, 72, 70, 61, 11],⟨areaIndex (0,1,7),true,(85557/500000)⟩⟩, .regular ⟨.polynomial 11,[60, 46, 44, 62, 59, 47, 12],⟨areaIndex (1,7,8),true,(140197/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(140197/1000000)⟩, ⟨areaIndex (0,1,7),true,(85557/500000)⟩, ⟨areaIndex (0,3,7),true,(39643/250000)⟩,
   ⟨areaIndex (4,5,7),true,(7791/62500)⟩, ⟨areaIndex (2,4,7),true,(22473/200000)⟩, ⟨areaIndex (1,3,9),true,(98833/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(24793/250000)⟩, ⟨areaIndex (2,4,9),true,(6737/62500)⟩, ⟨areaIndex (1,2,5),true,(22473/200000)⟩,
   ⟨areaIndex (4,5,7),false,(373503/1000000)⟩, ⟨areaIndex (0,2,7),false,(670753/1000000)⟩, ⟨areaIndex (0,1,7),false,(107981/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[76, 43, 4, 68, 72, 52, 10],⟨areaIndex (4,5,8),true,(124697/1000000)⟩⟩, .regular ⟨.polynomial 13,[78, 46, 58, 68, 77, 47, 34],⟨areaIndex (2,7,8),true,(40951/250000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 74, 63],⟨areaIndex (0,1,4),true,(178557/500000)⟩⟩, .regular ⟨.polynomial 15,[5, 75, 54],⟨areaIndex (0,3,4),true,(86143/250000)⟩⟩,
   .regular ⟨.polynomial 16,[75, 72, 3],⟨areaIndex (0,4,5),true,(310697/1000000)⟩⟩, .regular ⟨.polynomial 17,[66, 5, 50],⟨areaIndex (1,4,8),true,(326197/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[65, 6, 49],⟨areaIndex (1,5,7),true,(326197/1000000)⟩⟩, .regular ⟨.polynomial 19,[11, 5, 52],⟨areaIndex (2,4,8),true,(369169/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[60, 6, 51],⟨areaIndex (2,5,7),true,(87451/250000)⟩⟩, .regular ⟨.polynomial 21,[60, 57, 12],⟨areaIndex (3,4,5),true,(4854/15625)⟩⟩,
   .regular ⟨.polynomial 22,[59],⟨areaIndex (4,5,9),false,(156649/200000)⟩⟩, .regular ⟨.polynomial 23,[6],⟨areaIndex (0,2,5),true,(310697/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(310697/1000000)⟩, ⟨areaIndex (4,5,9),false,(156649/200000)⟩, ⟨areaIndex (3,4,5),true,(4854/15625)⟩,
   ⟨areaIndex (2,5,7),true,(87451/250000)⟩, ⟨areaIndex (2,4,8),true,(369169/1000000)⟩, ⟨areaIndex (1,5,7),true,(326197/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(326197/1000000)⟩, ⟨areaIndex (0,4,5),true,(310697/1000000)⟩, ⟨areaIndex (0,3,4),true,(86143/250000)⟩,
   ⟨areaIndex (0,1,4),true,(178557/500000)⟩, ⟨areaIndex (2,7,8),true,(40951/250000)⟩, ⟨areaIndex (4,5,8),true,(124697/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,5),false,(10771/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,0,2, true⟩,[54, 74, 85, 14, 94, 49],⟨areaIndex (0,2,7),false,(625311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,0,5, false⟩,[55, 75, 86, 15, 54, 44],⟨areaIndex (0,5,7),false,(307887/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,0,9, true⟩,[56, 76, 87, 16, 93, 44],⟨areaIndex (0,7,9),false,(638059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,1,2, true⟩,[57, 77, 88, 17, 58, 42],⟨areaIndex (1,2,7),false,(77259/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,1,5, false⟩,[58, 78, 89, 18, 96, 38],⟨areaIndex (1,5,7),false,(625311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[59, 79, 90, 19, 6, 26, 33],⟨areaIndex (2,5,7),false,(23321/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,4,5, false⟩,[60, 80, 91, 20, 14, 81],⟨areaIndex (4,5,7),true,(128717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[41, 0, 13, 81, 26, 77, 76],⟨areaIndex (2,3,7),true,(153003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[42, 20, 80, 15, 27, 78, 77],⟨areaIndex (2,3,8),true,(233911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,1,2, true⟩,[4, 65, 22, 81, 47, 5],⟨areaIndex (1,2,8),false,(24771/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[10, 70, 75, 1, 89, 87, 44],⟨areaIndex (1,4,8),false,(570393/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(570393/1000000)⟩, ⟨areaIndex (1,2,8),false,(24771/40000)⟩, ⟨areaIndex (2,3,8),true,(233911/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(153003/1000000)⟩, ⟨areaIndex (4,5,7),true,(128717/1000000)⟩, ⟨areaIndex (2,5,7),false,(23321/40000)⟩,
   ⟨areaIndex (1,5,7),false,(625311/1000000)⟩, ⟨areaIndex (1,2,7),false,(77259/125000)⟩, ⟨areaIndex (0,7,9),false,(638059/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(307887/500000)⟩, ⟨areaIndex (0,2,7),false,(625311/1000000)⟩, ⟨areaIndex (2,3,5),false,(10771/15625)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[11, 71, 76, 2, 81, 39],⟨areaIndex (2,4,8),false,(606257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[12, 72, 77, 3, 79, 15],⟨areaIndex (4,5,8),true,(135539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[41, 6, 17, 30, 107, 23, 105],⟨areaIndex (0,1,7),true,(40167/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[42, 1, 79, 19, 42],⟨areaIndex (4,5,8),false,(49323/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, true⟩,[3, 73, 26, 32, 54, 5],⟨areaIndex (1,2,7),false,(9549/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,9, true⟩,[4, 74, 27, 33, 94, 49, 47],⟨areaIndex (1,7,9),false,(667967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, false⟩,[5, 75, 28, 34, 84, 4],⟨areaIndex (4,5,7),true,(6579/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[12, 74, 29, 83, 19, 100],⟨areaIndex (0,5,8),true,(5879/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[13, 75, 30, 84, 57, 3],⟨areaIndex (1,2,8),false,(304321/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[14, 76, 31, 85, 98, 52, 3],⟨areaIndex (1,8,9),false,(734319/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 106, 95],⟨areaIndex (0,1,4),true,(77367/200000)⟩⟩, .regular ⟨.polynomial 25,[106, 3, 9],⟨areaIndex (0,4,5),true,(322603/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(322603/1000000)⟩, ⟨areaIndex (0,1,4),true,(77367/200000)⟩, ⟨areaIndex (1,8,9),false,(734319/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(304321/500000)⟩, ⟨areaIndex (0,5,8),true,(5879/62500)⟩, ⟨areaIndex (4,5,7),true,(6579/50000)⟩,
   ⟨areaIndex (1,7,9),false,(667967/1000000)⟩, ⟨areaIndex (1,2,7),false,(9549/15625)⟩, ⟨areaIndex (4,5,8),false,(49323/125000)⟩,
   ⟨areaIndex (0,1,7),true,(40167/200000)⟩, ⟨areaIndex (4,5,8),true,(135539/1000000)⟩, ⟨areaIndex (2,4,8),false,(606257/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[4, 103, 79],⟨areaIndex (0,5,7),true,(4376/15625)⟩⟩, .regular ⟨.polynomial 2,[88, 85, 6],⟨areaIndex (3,4,5),true,(15879/50000)⟩⟩,
   .regular ⟨.polynomial 27,[119, 92, 26, 104, 74],⟨areaIndex (1,2,5),true,(141719/1000000)⟩⟩, .regular ⟨.polynomial 28,[27, 46, 114, 93, 75],⟨areaIndex (2,5,9),true,(125623/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[97, 0, 95, 94, 27],⟨areaIndex (2,4,9),true,(29933/250000)⟩⟩, .regular ⟨.polynomial 30,[103, 86, 102, 15, 17],⟨areaIndex (4,5,7),true,(33813/250000)⟩⟩,
   .regular ⟨.polynomial 31,[30, 85, 5, 94, 23],⟨areaIndex (0,5,8),true,(94233/1000000)⟩⟩, .regular ⟨.polynomial 32,[4, 17, 105, 95, 58],⟨areaIndex (1,5,8),true,(97753/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[98, 91, 96, 6, 31],⟨areaIndex (4,5,8),true,(136473/1000000)⟩⟩, .regular ⟨.polynomial 34,[10, 36, 106, 33, 117, 6, 60],⟨areaIndex (0,1,7),true,(4141/20000)⟩⟩,
   .regular ⟨.polynomial 35,[42, 98, 96, 34, 117, 102, 61],⟨areaIndex (0,3,8),true,(46599/250000)⟩⟩, .regular ⟨.polynomial 11,[108, 94, 92, 110, 41, 95, 60],⟨areaIndex (1,7,8),true,(74021/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(74021/500000)⟩, ⟨areaIndex (0,3,8),true,(46599/250000)⟩, ⟨areaIndex (0,1,7),true,(4141/20000)⟩,
   ⟨areaIndex (4,5,8),true,(136473/1000000)⟩, ⟨areaIndex (1,5,8),true,(97753/1000000)⟩, ⟨areaIndex (0,5,8),true,(94233/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(33813/250000)⟩, ⟨areaIndex (2,4,9),true,(29933/250000)⟩, ⟨areaIndex (2,5,9),true,(125623/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(141719/1000000)⟩, ⟨areaIndex (3,4,5),true,(15879/50000)⟩, ⟨areaIndex (0,5,7),true,(4376/15625)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[124, 96, 12, 27, 36, 99, 63],⟨areaIndex (0,3,7),true,(166671/1000000)⟩⟩, .regular ⟨.polynomial 14,[3, 121, 110],⟨areaIndex (0,1,4),true,(7861/20000)⟩⟩,
   .regular ⟨.polynomial 15,[1, 122, 101],⟨areaIndex (0,3,4),true,(352671/1000000)⟩⟩, .regular ⟨.polynomial 16,[122, 8, 6],⟨areaIndex (0,4,5),true,(161853/500000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 119, 95],⟨areaIndex (0,5,7),true,(280233/1000000)⟩⟩, .regular ⟨.polynomial 17,[114, 5, 98],⟨areaIndex (1,4,8),true,(167021/500000)⟩⟩,
   .regular ⟨.polynomial 21,[105, 102, 12],⟨areaIndex (3,4,5),true,(80313/250000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (0,2,5),true,(161853/500000)⟩⟩,
   .regular ⟨.polynomial 24,[1],⟨areaIndex (2,3,5),false,(169687/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[98, 118, 129, 11, 1, 18, 72],⟨areaIndex (2,5,7),false,(577597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[79, 13, 14, 4, 64, 115, 114],⟨areaIndex (2,3,8),true,(237281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,1,2, true⟩,[35, 104, 11, 120, 85, 26],⟨areaIndex (1,2,7),false,(605091/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,7),false,(605091/1000000)⟩, ⟨areaIndex (2,3,8),true,(237281/1000000)⟩, ⟨areaIndex (2,5,7),false,(577597/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(169687/250000)⟩, ⟨areaIndex (0,2,5),true,(161853/500000)⟩, ⟨areaIndex (3,4,5),true,(80313/250000)⟩,
   ⟨areaIndex (1,4,8),true,(167021/500000)⟩, ⟨areaIndex (0,5,7),true,(280233/1000000)⟩, ⟨areaIndex (0,4,5),true,(161853/500000)⟩,
   ⟨areaIndex (0,3,4),true,(352671/1000000)⟩, ⟨areaIndex (0,1,4),true,(7861/20000)⟩, ⟨areaIndex (0,3,7),true,(166671/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,8), 7,4,5, false⟩,[36, 105, 12, 121, 122, 15],⟨areaIndex (4,5,7),true,(33851/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[4, 108, 113, 2, 127, 125, 82],⟨areaIndex (1,4,8),false,(565923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[5, 109, 114, 3, 119, 77],⟨areaIndex (2,4,8),false,(602347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[6, 110, 115, 4, 117, 8],⟨areaIndex (4,5,8),true,(69553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[79, 3, 55, 68, 145, 14, 143],⟨areaIndex (0,1,7),true,(215507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,9, true⟩,[2, 110, 63, 69, 130, 85, 31],⟨areaIndex (1,7,9),false,(663793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[8, 109, 64, 118, 10, 13],⟨areaIndex (0,5,8),true,(97241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[9, 110, 65, 119, 92, 7],⟨areaIndex (1,2,8),false,(121267/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[10, 111, 66, 120, 133, 87, 2],⟨areaIndex (1,8,9),false,(4573/6250)⟩⟩, .regular ⟨.polynomial 0,[4, 141, 130],⟨areaIndex (0,1,4),true,(401507/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[23, 3, 117],⟨areaIndex (0,3,5),true,(376637/1000000)⟩⟩, .regular ⟨.polynomial 26,[4, 138, 114],⟨areaIndex (0,5,7),true,(283241/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(283241/1000000)⟩, ⟨areaIndex (0,3,5),true,(376637/1000000)⟩, ⟨areaIndex (0,1,4),true,(401507/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(4573/6250)⟩, ⟨areaIndex (1,2,8),false,(121267/200000)⟩, ⟨areaIndex (0,5,8),true,(97241/1000000)⟩,
   ⟨areaIndex (1,7,9),false,(663793/1000000)⟩, ⟨areaIndex (0,1,7),true,(215507/1000000)⟩, ⟨areaIndex (4,5,8),true,(69553/500000)⟩,
   ⟨areaIndex (2,4,8),false,(602347/1000000)⟩, ⟨areaIndex (1,4,8),false,(565923/1000000)⟩, ⟨areaIndex (4,5,7),true,(33851/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 2,[123, 120, 11],⟨areaIndex (3,4,5),true,(80351/250000)⟩⟩, .regular ⟨.polynomial 27,[154, 127, 17, 139, 109],⟨areaIndex (1,2,5),true,(72249/500000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 33, 149, 128, 110],⟨areaIndex (2,5,9),true,(131771/1000000)⟩⟩, .regular ⟨.polynomial 29,[132, 0, 130, 129, 18],⟨areaIndex (2,4,9),true,(122899/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[138, 121, 137, 12, 14],⟨areaIndex (4,5,7),true,(136907/1000000)⟩⟩, .regular ⟨.polynomial 31,[21, 120, 5, 129, 19],⟨areaIndex (0,5,8),true,(3909/40000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 14, 140, 130, 93],⟨areaIndex (1,5,8),true,(49397/500000)⟩⟩, .regular ⟨.polynomial 33,[133, 126, 131, 6, 22],⟨areaIndex (4,5,8),true,(139127/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[9, 84, 128, 156, 8, 137, 95],⟨areaIndex (0,3,7),true,(172087/1000000)⟩⟩, .regular ⟨.polynomial 35,[30, 133, 131, 25, 152, 137, 96],⟨areaIndex (0,3,8),true,(23939/125000)⟩⟩,
   .regular ⟨.polynomial 11,[143, 129, 127, 145, 28, 130, 95],⟨areaIndex (1,7,8),true,(74673/500000)⟩⟩, .regular ⟨.polynomial 39,[132, 74, 7, 131, 138, 6, 100],⟨areaIndex (5,7,9),true,(185273/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(185273/1000000)⟩, ⟨areaIndex (1,7,8),true,(74673/500000)⟩, ⟨areaIndex (0,3,8),true,(23939/125000)⟩,
   ⟨areaIndex (0,3,7),true,(172087/1000000)⟩, ⟨areaIndex (4,5,8),true,(139127/1000000)⟩, ⟨areaIndex (1,5,8),true,(49397/500000)⟩,
   ⟨areaIndex (0,5,8),true,(3909/40000)⟩, ⟨areaIndex (4,5,7),true,(136907/1000000)⟩, ⟨areaIndex (2,4,9),true,(122899/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(131771/1000000)⟩, ⟨areaIndex (1,2,5),true,(72249/500000)⟩, ⟨areaIndex (3,4,5),true,(80351/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 15,[3, 156, 135],⟨areaIndex (0,3,4),true,(358087/1000000)⟩⟩, .regular ⟨.polynomial 16,[156, 7, 5],⟨areaIndex (0,4,5),true,(82463/250000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 153, 129],⟨areaIndex (0,5,7),true,(11349/40000)⟩⟩, .regular ⟨.polynomial 17,[148, 4, 132],⟨areaIndex (1,4,8),true,(167673/500000)⟩⟩,
   .regular ⟨.polynomial 21,[139, 136, 11],⟨areaIndex (3,4,5),true,(322907/1000000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (0,2,5),true,(82463/250000)⟩⟩,
   .regular ⟨.polynomial 24,[1],⟨areaIndex (2,3,5),false,(677093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[132, 152, 163, 26, 1, 17, 106],⟨areaIndex (2,5,7),false,(288227/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[113, 12, 13, 4, 98, 149, 148],⟨areaIndex (2,3,8),true,(118927/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,1,2, true⟩,[31, 138, 10, 154, 119, 25],⟨areaIndex (1,2,7),false,(301781/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,4,5, false⟩,[32, 139, 11, 155, 156, 14],⟨areaIndex (4,5,7),true,(13691/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[4, 142, 147, 2, 161, 159, 116],⟨areaIndex (1,4,8),false,(141303/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(141303/250000)⟩, ⟨areaIndex (4,5,7),true,(13691/100000)⟩, ⟨areaIndex (1,2,7),false,(301781/500000)⟩,
   ⟨areaIndex (2,3,8),true,(118927/500000)⟩, ⟨areaIndex (2,5,7),false,(288227/500000)⟩, ⟨areaIndex (2,3,5),false,(677093/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(82463/250000)⟩, ⟨areaIndex (3,4,5),true,(322907/1000000)⟩, ⟨areaIndex (1,4,8),true,(167673/500000)⟩,
   ⟨areaIndex (0,5,7),true,(11349/40000)⟩, ⟨areaIndex (0,4,5),true,(82463/250000)⟩, ⟨areaIndex (0,3,4),true,(358087/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[5, 143, 148, 3, 153, 111],⟨areaIndex (2,4,8),false,(24069/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[6, 144, 149, 4, 151, 8],⟨areaIndex (4,5,8),true,(69837/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[113, 3, 89, 102, 179, 28, 177],⟨areaIndex (0,1,7),true,(2737/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,9, true⟩,[2, 144, 97, 103, 164, 119, 30],⟨areaIndex (1,7,9),false,(663137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[8, 143, 98, 152, 10, 13],⟨areaIndex (0,5,8),true,(98989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[9, 144, 99, 153, 126, 7],⟨areaIndex (1,2,8),false,(302901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[10, 145, 100, 154, 167, 121, 2],⟨areaIndex (1,8,9),false,(731153/1000000)⟩⟩, .regular ⟨.polynomial 0,[4, 175, 164],⟨areaIndex (0,1,4),true,(2531/6250)⟩⟩,
   .regular ⟨.polynomial 38,[22, 3, 151],⟨areaIndex (0,3,5),true,(383501/1000000)⟩⟩, .regular ⟨.polynomial 25,[176, 4, 7],⟨areaIndex (0,4,5),true,(331663/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 173, 149],⟨areaIndex (0,5,7),true,(284989/1000000)⟩⟩, .regular ⟨.polynomial 40,[12, 151, 23],⟨areaIndex (4,5,9),true,(415183/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(415183/1000000)⟩, ⟨areaIndex (0,5,7),true,(284989/1000000)⟩, ⟨areaIndex (0,4,5),true,(331663/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(383501/1000000)⟩, ⟨areaIndex (0,1,4),true,(2531/6250)⟩, ⟨areaIndex (1,8,9),false,(731153/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(302901/500000)⟩, ⟨areaIndex (0,5,8),true,(98989/1000000)⟩, ⟨areaIndex (1,7,9),false,(663137/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(2737/12500)⟩, ⟨areaIndex (4,5,8),true,(69837/500000)⟩, ⟨areaIndex (2,4,8),false,(24069/40000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 27,[189, 162, 18, 174, 144],⟨areaIndex (1,2,5),true,(36453/250000)⟩⟩, .regular ⟨.polynomial 28,[19, 33, 184, 163, 145],⟨areaIndex (2,5,9),true,(133849/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[167, 0, 165, 164, 19],⟨areaIndex (2,4,9),true,(123639/1000000)⟩⟩, .regular ⟨.polynomial 41,[188, 160, 26, 166, 128],⟨areaIndex (0,3,9),true,(210539/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[174, 157, 173, 14, 16],⟨areaIndex (4,5,7),true,(34293/250000)⟩⟩, .regular ⟨.polynomial 42,[23, 5, 7, 3, 128],⟨areaIndex (0,5,9),true,(211661/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[24, 157, 7, 166, 22],⟨areaIndex (0,5,8),true,(99193/1000000)⟩⟩, .regular ⟨.polynomial 32,[6, 17, 177, 167, 130],⟨areaIndex (1,5,8),true,(3097/31250)⟩⟩,
   .regular ⟨.polynomial 9,[11, 120, 164, 192, 9, 173, 131],⟨areaIndex (0,3,7),true,(173279/1000000)⟩⟩, .regular ⟨.polynomial 35,[32, 169, 167, 27, 188, 173, 132],⟨areaIndex (0,3,8),true,(194101/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[179, 165, 163, 181, 30, 166, 131],⟨areaIndex (1,7,8),true,(149563/1000000)⟩⟩, .regular ⟨.polynomial 39,[168, 110, 8, 167, 174, 6, 136],⟨areaIndex (5,7,9),true,(185579/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(185579/1000000)⟩, ⟨areaIndex (1,7,8),true,(149563/1000000)⟩, ⟨areaIndex (0,3,8),true,(194101/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(173279/1000000)⟩, ⟨areaIndex (1,5,8),true,(3097/31250)⟩, ⟨areaIndex (0,5,8),true,(99193/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(211661/1000000)⟩, ⟨areaIndex (4,5,7),true,(34293/250000)⟩, ⟨areaIndex (0,3,9),true,(210539/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(123639/1000000)⟩, ⟨areaIndex (2,5,9),true,(133849/1000000)⟩, ⟨areaIndex (1,2,5),true,(36453/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 15,[3, 192, 171],⟨areaIndex (0,3,4),true,(359279/1000000)⟩⟩, .regular ⟨.polynomial 16,[192, 6, 23],⟨areaIndex (0,4,5),true,(331867/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 189, 165],⟨areaIndex (0,5,7),true,(285193/1000000)⟩⟩, .regular ⟨.polynomial 17,[184, 4, 168],⟨areaIndex (1,4,8),true,(335563/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[175, 172, 11],⟨areaIndex (3,4,5),true,(80793/250000)⟩⟩, .regular ⟨.polynomial 43,[12, 169, 5],⟨areaIndex (4,5,9),true,(415751/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (0,2,5),true,(331867/1000000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,5),false,(169207/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[169, 189, 200, 29, 1, 19, 143],⟨areaIndex (2,5,7),false,(576027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[150, 31, 13, 5, 135, 186, 185],⟨areaIndex (2,3,8),true,(59489/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,1,2, true⟩,[34, 175, 11, 191, 156, 28],⟨areaIndex (1,2,7),false,(60329/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[3, 178, 183, 1, 197, 195, 152],⟨areaIndex (1,4,8),false,(282549/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(282549/500000)⟩, ⟨areaIndex (1,2,7),false,(60329/100000)⟩, ⟨areaIndex (2,3,8),true,(59489/250000)⟩,
   ⟨areaIndex (2,5,7),false,(576027/1000000)⟩, ⟨areaIndex (2,3,5),false,(169207/250000)⟩, ⟨areaIndex (0,2,5),true,(331867/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(415751/1000000)⟩, ⟨areaIndex (3,4,5),true,(80793/250000)⟩, ⟨areaIndex (1,4,8),true,(335563/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(285193/1000000)⟩, ⟨areaIndex (0,4,5),true,(331867/1000000)⟩, ⟨areaIndex (0,3,4),true,(359279/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[4, 179, 184, 2, 189, 147],⟨areaIndex (2,4,8),false,(4813/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[5, 180, 185, 3, 187, 8],⟨areaIndex (4,5,8),true,(27953/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[149, 21, 125, 138, 215, 30, 213],⟨areaIndex (0,1,7),true,(22037/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,9, true⟩,[2, 180, 133, 139, 200, 155, 32],⟨areaIndex (1,7,9),false,(663013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[7, 179, 134, 188, 9, 13],⟨areaIndex (0,5,8),true,(12453/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[8, 180, 135, 189, 162, 6],⟨areaIndex (1,2,8),false,(605651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[9, 181, 136, 190, 203, 157, 2],⟨areaIndex (1,8,9),false,(22843/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[152, 26, 187, 190, 27, 209, 25],⟨areaIndex (0,7,9),true,(1981/8000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 212, 201],⟨areaIndex (0,1,4),true,(40637/100000)⟩⟩, .regular ⟨.polynomial 38,[23, 4, 188],⟨areaIndex (0,3,5),true,(15469/40000)⟩⟩,
   .regular ⟨.polynomial 25,[213, 5, 8],⟨areaIndex (0,4,5),true,(332389/1000000)⟩⟩, .regular ⟨.polynomial 44,[215, 3, 187],⟨areaIndex (0,4,9),true,(3469/8000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(3469/8000)⟩, ⟨areaIndex (0,4,5),true,(332389/1000000)⟩, ⟨areaIndex (0,3,5),true,(15469/40000)⟩,
   ⟨areaIndex (0,1,4),true,(40637/100000)⟩, ⟨areaIndex (0,7,9),true,(1981/8000)⟩, ⟨areaIndex (1,8,9),false,(22843/31250)⟩,
   ⟨areaIndex (1,2,8),false,(605651/1000000)⟩, ⟨areaIndex (0,5,8),true,(12453/125000)⟩, ⟨areaIndex (1,7,9),false,(663013/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(22037/100000)⟩, ⟨areaIndex (4,5,8),true,(27953/200000)⟩, ⟨areaIndex (2,4,8),false,(4813/8000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 26,[7, 211, 187],⟨areaIndex (0,5,7),true,(35703/125000)⟩⟩, .regular ⟨.polynomial 27,[226, 199, 18, 211, 181],⟨areaIndex (1,2,5),true,(73121/500000)⟩⟩,
   .regular ⟨.polynomial 28,[19, 35, 221, 200, 182],⟨areaIndex (2,5,9),true,(5377/40000)⟩⟩, .regular ⟨.polynomial 29,[204, 0, 202, 201, 19],⟨areaIndex (2,4,9),true,(123809/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[225, 197, 27, 203, 165],⟨areaIndex (0,3,9),true,(210901/1000000)⟩⟩, .regular ⟨.polynomial 30,[211, 194, 210, 15, 17],⟨areaIndex (4,5,7),true,(27443/200000)⟩⟩,
   .regular ⟨.polynomial 42,[23, 24, 7, 3, 165],⟨areaIndex (0,5,9),true,(106597/500000)⟩⟩, .regular ⟨.polynomial 31,[24, 194, 6, 203, 22],⟨areaIndex (0,5,8),true,(49847/500000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 18, 214, 204, 167],⟨areaIndex (1,5,8),true,(9919/100000)⟩⟩, .regular ⟨.polynomial 9,[11, 157, 201, 229, 8, 210, 168],⟨areaIndex (0,3,7),true,(10863/62500)⟩⟩,
   .regular ⟨.polynomial 35,[33, 206, 204, 27, 225, 210, 169],⟨areaIndex (0,3,8),true,(194887/1000000)⟩⟩, .regular ⟨.polynomial 11,[216, 202, 200, 218, 31, 203, 168],⟨areaIndex (1,7,8),true,(149599/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(149599/1000000)⟩, ⟨areaIndex (0,3,8),true,(194887/1000000)⟩, ⟨areaIndex (0,3,7),true,(10863/62500)⟩,
   ⟨areaIndex (1,5,8),true,(9919/100000)⟩, ⟨areaIndex (0,5,8),true,(49847/500000)⟩, ⟨areaIndex (0,5,9),true,(106597/500000)⟩,
   ⟨areaIndex (4,5,7),true,(27443/200000)⟩, ⟨areaIndex (0,3,9),true,(210901/1000000)⟩, ⟨areaIndex (2,4,9),true,(123809/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(5377/40000)⟩, ⟨areaIndex (1,2,5),true,(73121/500000)⟩, ⟨areaIndex (0,5,7),true,(35703/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 39,[205, 147, 8, 204, 211, 6, 173],⟨areaIndex (5,7,9),true,(185643/1000000)⟩⟩, .regular ⟨.polynomial 15,[3, 229, 208],⟨areaIndex (0,3,4),true,(5622/15625)⟩⟩,
   .regular ⟨.polynomial 16,[229, 6, 24],⟨areaIndex (0,4,5),true,(332459/1000000)⟩⟩, .regular ⟨.polynomial 37,[7, 226, 202],⟨areaIndex (0,5,7),true,(142847/500000)⟩⟩,
   .regular ⟨.polynomial 17,[221, 4, 205],⟨areaIndex (1,4,8),true,(335599/1000000)⟩⟩, .regular ⟨.polynomial 21,[212, 209, 11],⟨areaIndex (3,4,5),true,(64643/200000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 206, 5],⟨areaIndex (4,5,9),true,(207929/500000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (0,2,5),true,(332459/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,5),false,(135357/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[206, 226, 237, 30, 1, 19, 180],⟨areaIndex (2,5,7),false,(575897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[187, 32, 13, 5, 172, 223, 222],⟨areaIndex (2,3,8),true,(9519/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,1,2, true⟩,[35, 212, 11, 228, 193, 29],⟨areaIndex (1,2,7),false,(120647/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,7),false,(120647/200000)⟩, ⟨areaIndex (2,3,8),true,(9519/40000)⟩, ⟨areaIndex (2,5,7),false,(575897/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(135357/200000)⟩, ⟨areaIndex (0,2,5),true,(332459/1000000)⟩, ⟨areaIndex (4,5,9),true,(207929/500000)⟩,
   ⟨areaIndex (3,4,5),true,(64643/200000)⟩, ⟨areaIndex (1,4,8),true,(335599/1000000)⟩, ⟨areaIndex (0,5,7),true,(142847/500000)⟩,
   ⟨areaIndex (0,4,5),true,(332459/1000000)⟩, ⟨areaIndex (0,3,4),true,(5622/15625)⟩, ⟨areaIndex (5,7,9),true,(185643/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[3, 215, 220, 1, 234, 232, 189],⟨areaIndex (1,4,8),false,(565079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[4, 216, 221, 2, 226, 184],⟨areaIndex (2,4,8),false,(601609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[5, 217, 222, 3, 224, 8],⟨areaIndex (4,5,8),true,(139779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[186, 21, 162, 175, 252, 30, 250],⟨areaIndex (0,1,7),true,(44189/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,9, true⟩,[2, 217, 170, 176, 237, 192, 33],⟨areaIndex (1,7,9),false,(26519/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[7, 216, 171, 225, 9, 13],⟨areaIndex (0,5,8),true,(99823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[8, 217, 172, 226, 199, 6],⟨areaIndex (1,2,8),false,(605609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[9, 218, 173, 227, 240, 194, 2],⟨areaIndex (1,8,9),false,(365461/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[189, 26, 224, 227, 27, 32, 25],⟨areaIndex (0,7,9),true,(248303/1000000)⟩⟩, .regular ⟨.polynomial 0,[5, 249, 238],⟨areaIndex (0,1,4),true,(81389/200000)⟩⟩,
   .regular ⟨.polynomial 38,[23, 4, 225],⟨areaIndex (0,3,5),true,(38771/100000)⟩⟩, .regular ⟨.polynomial 25,[250, 5, 8],⟨areaIndex (0,4,5),true,(166301/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(166301/500000)⟩, ⟨areaIndex (0,3,5),true,(38771/100000)⟩, ⟨areaIndex (0,1,4),true,(81389/200000)⟩,
   ⟨areaIndex (0,7,9),true,(248303/1000000)⟩, ⟨areaIndex (1,8,9),false,(365461/500000)⟩, ⟨areaIndex (1,2,8),false,(605609/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(99823/1000000)⟩, ⟨areaIndex (1,7,9),false,(26519/40000)⟩, ⟨areaIndex (0,1,7),true,(44189/200000)⟩,
   ⟨areaIndex (4,5,8),true,(139779/1000000)⟩, ⟨areaIndex (2,4,8),false,(601609/1000000)⟩, ⟨areaIndex (1,4,8),false,(565079/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 44,[252, 3, 224],⟨areaIndex (0,4,9),true,(434303/1000000)⟩⟩, .regular ⟨.polynomial 26,[7, 248, 224],⟨areaIndex (0,5,7),true,(285823/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[263, 236, 18, 248, 218],⟨areaIndex (1,2,5),true,(146369/1000000)⟩⟩, .regular ⟨.polynomial 28,[19, 35, 258, 237, 219],⟨areaIndex (2,5,9),true,(8411/62500)⟩⟩,
   .regular ⟨.polynomial 29,[241, 0, 239, 238, 19],⟨areaIndex (2,4,9),true,(123849/1000000)⟩⟩, .regular ⟨.polynomial 41,[262, 234, 27, 240, 202],⟨areaIndex (0,3,9),true,(105531/500000)⟩⟩,
   .regular ⟨.polynomial 45,[242, 235, 241, 24, 203],⟨areaIndex (3,5,9),true,(58027/250000)⟩⟩, .regular ⟨.polynomial 30,[249, 232, 248, 16, 18],⟨areaIndex (4,5,7),true,(68611/500000)⟩⟩,
   .regular ⟨.polynomial 42,[24, 25, 8, 4, 203],⟨areaIndex (0,5,9),true,(42723/200000)⟩⟩, .regular ⟨.polynomial 31,[25, 232, 7, 241, 23],⟨areaIndex (0,5,8),true,(24961/250000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 19, 252, 242, 205],⟨areaIndex (1,5,8),true,(99213/1000000)⟩⟩, .regular ⟨.polynomial 9,[12, 195, 239, 267, 9, 248, 206],⟨areaIndex (0,3,7),true,(173971/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(173971/1000000)⟩, ⟨areaIndex (1,5,8),true,(99213/1000000)⟩, ⟨areaIndex (0,5,8),true,(24961/250000)⟩,
   ⟨areaIndex (0,5,9),true,(42723/200000)⟩, ⟨areaIndex (4,5,7),true,(68611/500000)⟩, ⟨areaIndex (3,5,9),true,(58027/250000)⟩,
   ⟨areaIndex (0,3,9),true,(105531/500000)⟩, ⟨areaIndex (2,4,9),true,(123849/1000000)⟩, ⟨areaIndex (2,5,9),true,(8411/62500)⟩,
   ⟨areaIndex (1,2,5),true,(146369/1000000)⟩, ⟨areaIndex (0,5,7),true,(285823/1000000)⟩, ⟨areaIndex (0,4,9),true,(434303/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 35,[34, 244, 242, 28, 263, 248, 207],⟨areaIndex (0,3,8),true,(195137/1000000)⟩⟩, .regular ⟨.polynomial 11,[254, 240, 238, 256, 32, 241, 206],⟨areaIndex (1,7,8),true,(29921/200000)⟩⟩,
   .regular ⟨.polynomial 39,[243, 185, 9, 242, 249, 6, 211],⟨areaIndex (5,7,9),true,(92829/500000)⟩⟩, .regular ⟨.polynomial 15,[3, 267, 246],⟨areaIndex (0,3,4),true,(359971/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[267, 6, 25],⟨areaIndex (0,4,5),true,(332623/1000000)⟩⟩, .regular ⟨.polynomial 37,[7, 264, 240],⟨areaIndex (0,5,7),true,(71461/250000)⟩⟩,
   .regular ⟨.polynomial 17,[259, 4, 243],⟨areaIndex (1,4,8),true,(67121/200000)⟩⟩, .regular ⟨.polynomial 18,[8, 5, 242],⟨areaIndex (1,5,7),true,(170909/500000)⟩⟩,
   .regular ⟨.polynomial 21,[251, 248, 12],⟨areaIndex (3,4,5),true,(161611/500000)⟩⟩, .regular ⟨.polynomial 43,[13, 245, 6],⟨areaIndex (4,5,9),true,(10397/25000)⟩⟩,
   .regular ⟨.polynomial 23,[5],⟨areaIndex (0,2,5),true,(332623/1000000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,5),false,(338389/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(338389/500000)⟩, ⟨areaIndex (0,2,5),true,(332623/1000000)⟩, ⟨areaIndex (4,5,9),true,(10397/25000)⟩,
   ⟨areaIndex (3,4,5),true,(161611/500000)⟩, ⟨areaIndex (1,5,7),true,(170909/500000)⟩, ⟨areaIndex (1,4,8),true,(67121/200000)⟩,
   ⟨areaIndex (0,5,7),true,(71461/250000)⟩, ⟨areaIndex (0,4,5),true,(332623/1000000)⟩, ⟨areaIndex (0,3,4),true,(359971/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(92829/500000)⟩, ⟨areaIndex (1,7,8),true,(29921/200000)⟩, ⟨areaIndex (0,3,8),true,(195137/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[245, 265, 276, 32, 1, 21, 219],⟨areaIndex (2,5,7),false,(575859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[226, 17, 5, 266, 211, 262, 261],⟨areaIndex (2,3,7),true,(153807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[227, 35, 15, 7, 212, 263, 262],⟨areaIndex (2,3,8),true,(237979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,1,2, true⟩,[38, 252, 13, 268, 233, 32],⟨areaIndex (1,2,7),false,(603223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[4, 255, 260, 1, 285, 240],⟨areaIndex (0,3,8),false,(58949/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[5, 256, 261, 2, 215, 232],⟨areaIndex (1,3,8),false,(2166/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[6, 257, 262, 3, 276, 274, 231],⟨areaIndex (1,4,8),false,(141269/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[7, 258, 263, 4, 7],⟨areaIndex (2,3,8),false,(245389/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[8, 259, 264, 5, 269, 227],⟨areaIndex (2,4,8),false,(300803/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[9, 260, 265, 6, 230, 226],⟨areaIndex (3,4,8),false,(447783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[10, 261, 266, 7, 268, 13],⟨areaIndex (4,5,8),true,(69891/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[230, 27, 206, 219, 296, 37, 294],⟨areaIndex (0,1,7),true,(11059/50000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(11059/50000)⟩, ⟨areaIndex (4,5,8),true,(69891/500000)⟩, ⟨areaIndex (3,4,8),false,(447783/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(300803/500000)⟩, ⟨areaIndex (2,3,8),false,(245389/500000)⟩, ⟨areaIndex (1,4,8),false,(141269/250000)⟩,
   ⟨areaIndex (1,3,8),false,(2166/3125)⟩, ⟨areaIndex (0,3,8),false,(58949/100000)⟩, ⟨areaIndex (1,2,7),false,(603223/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(237979/1000000)⟩, ⟨areaIndex (2,3,7),true,(153807/1000000)⟩, ⟨areaIndex (2,5,7),false,(575859/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[231, 28, 207, 220, 271, 265, 29],⟨areaIndex (3,7,9),true,(27811/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,5, true⟩,[232, 2, 269, 209, 13, 16],⟨areaIndex (3,5,8),false,(27661/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,9, true⟩,[5, 263, 216, 222, 283, 238, 42],⟨areaIndex (1,7,9),false,(165741/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,8, false⟩,[6, 264, 217, 223, 12, 5],⟨areaIndex (3,7,8),false,(258139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,5,8, true⟩,[7, 265, 218, 224, 272, 192],⟨areaIndex (5,7,8),false,(30689/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[16, 264, 219, 273, 18, 23],⟨areaIndex (0,5,8),true,(99881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[17, 265, 220, 274, 247, 14],⟨areaIndex (1,2,8),false,(605597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[18, 266, 221, 275, 288, 242, 4],⟨areaIndex (1,8,9),false,(365453/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[237, 36, 272, 275, 38, 43, 35],⟨areaIndex (0,7,9),true,(248593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,4, true⟩,[11, 270, 271, 276, 289, 14],⟨areaIndex (1,4,7),false,(283413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,2,3, true⟩,[12, 271, 272, 277, 243, 14],⟨areaIndex (2,3,7),false,(43809/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,2,4, true⟩,[13, 272, 273, 278, 284, 14],⟨areaIndex (2,4,7),false,(321961/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(321961/1000000)⟩, ⟨areaIndex (2,3,7),false,(43809/125000)⟩, ⟨areaIndex (1,4,7),false,(283413/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(248593/1000000)⟩, ⟨areaIndex (1,8,9),false,(365453/500000)⟩, ⟨areaIndex (1,2,8),false,(605597/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(99881/1000000)⟩, ⟨areaIndex (5,7,8),false,(30689/125000)⟩, ⟨areaIndex (3,7,8),false,(258139/1000000)⟩,
   ⟨areaIndex (1,7,9),false,(165741/250000)⟩, ⟨areaIndex (3,5,8),false,(27661/100000)⟩, ⟨areaIndex (3,7,9),true,(27811/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,3,4, true⟩,[14, 273, 274, 279, 14],⟨areaIndex (3,4,7),false,(261783/1000000)⟩⟩, .regular ⟨.polynomial 0,[13, 301, 290],⟨areaIndex (0,1,4),true,(20359/50000)⟩⟩,
   .regular ⟨.polynomial 38,[37, 8, 277],⟨areaIndex (0,3,5),true,(194009/500000)⟩⟩, .regular ⟨.polynomial 25,[302, 9, 16],⟨areaIndex (0,4,5),true,(332663/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[304, 7, 276],⟨areaIndex (0,4,9),true,(434593/1000000)⟩⟩, .regular ⟨.polynomial 26,[11, 300, 276],⟨areaIndex (0,5,7),true,(285881/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[23, 295, 279],⟨areaIndex (1,7,8),false,(94769/250000)⟩⟩, .regular ⟨.polynomial 27,[316, 289, 32, 301, 271],⟨areaIndex (1,2,5),true,(36601/250000)⟩⟩,
   .regular ⟨.polynomial 28,[33, 51, 311, 290, 272],⟨areaIndex (2,5,9),true,(26923/200000)⟩⟩, .regular ⟨.polynomial 29,[294, 0, 292, 291, 33],⟨areaIndex (2,4,9),true,(123859/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[315, 287, 42, 293, 255],⟨areaIndex (0,3,9),true,(211111/1000000)⟩⟩, .regular ⟨.polynomial 47,[32, 288, 294, 289, 256],⟨areaIndex (3,8,9),true,(157121/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(157121/1000000)⟩, ⟨areaIndex (0,3,9),true,(211111/1000000)⟩, ⟨areaIndex (2,4,9),true,(123859/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(26923/200000)⟩, ⟨areaIndex (1,2,5),true,(36601/250000)⟩, ⟨areaIndex (1,7,8),false,(94769/250000)⟩,
   ⟨areaIndex (0,5,7),true,(285881/1000000)⟩, ⟨areaIndex (0,4,9),true,(434593/1000000)⟩, ⟨areaIndex (0,4,5),true,(332663/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(194009/500000)⟩, ⟨areaIndex (0,1,4),true,(20359/50000)⟩, ⟨areaIndex (3,4,7),false,(261783/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 30,[302, 285, 301, 25, 29],⟨areaIndex (4,5,7),true,(137223/1000000)⟩⟩, .regular ⟨.polynomial 42,[38, 39, 9, 4, 256],⟨areaIndex (0,5,9),true,(6679/31250)⟩⟩,
   .regular ⟨.polynomial 31,[39, 285, 8, 294, 37],⟨areaIndex (0,5,8),true,(99887/1000000)⟩⟩, .regular ⟨.polynomial 32,[7, 28, 305, 295, 258],⟨areaIndex (1,5,8),true,(99219/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[13, 248, 292, 320, 10, 301, 259],⟨areaIndex (0,3,7),true,(174021/1000000)⟩⟩, .regular ⟨.polynomial 35,[49, 297, 295, 42, 316, 301, 260],⟨areaIndex (0,3,8),true,(24401/125000)⟩⟩,
   .regular ⟨.polynomial 11,[307, 293, 291, 309, 47, 294, 259],⟨areaIndex (1,7,8),true,(74803/500000)⟩⟩, .regular ⟨.polynomial 39,[296, 238, 9, 295, 302, 6, 264],⟨areaIndex (5,7,9),true,(185661/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[3, 320, 299],⟨areaIndex (0,3,4),true,(360021/1000000)⟩⟩, .regular ⟨.polynomial 16,[320, 6, 34],⟨areaIndex (0,4,5),true,(332669/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 317, 293],⟨areaIndex (0,5,7),true,(285887/1000000)⟩⟩, .regular ⟨.polynomial 17,[312, 4, 296],⟨areaIndex (1,4,8),true,(167803/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(167803/500000)⟩, ⟨areaIndex (0,5,7),true,(285887/1000000)⟩, ⟨areaIndex (0,4,5),true,(332669/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(360021/1000000)⟩, ⟨areaIndex (5,7,9),true,(185661/1000000)⟩, ⟨areaIndex (1,7,8),true,(74803/500000)⟩,
   ⟨areaIndex (0,3,8),true,(24401/125000)⟩, ⟨areaIndex (0,3,7),true,(174021/1000000)⟩, ⟨areaIndex (1,5,8),true,(99219/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(99887/1000000)⟩, ⟨areaIndex (0,5,9),true,(6679/31250)⟩, ⟨areaIndex (4,5,7),true,(137223/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 21,[303, 300, 11],⟨areaIndex (3,4,5),true,(323223/1000000)⟩⟩, .regular ⟨.polynomial 43,[12, 297, 5],⟨areaIndex (4,5,9),true,(103971/250000)⟩⟩,
   .regular ⟨.polynomial 48,[0],⟨areaIndex (2,5,9),false,(146029/250000)⟩⟩, .regular ⟨.polynomial 49,[2],⟨areaIndex (3,5,9),false,(276511/500000)⟩⟩,
   .regular ⟨.polynomial 23,[6],⟨areaIndex (0,2,5),true,(332669/1000000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (2,3,5),false,(676777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[299, 319, 330, 42, 1, 22, 273],⟨areaIndex (2,5,7),false,(575849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,5, false⟩,[280, 44, 15, 7, 299, 289],⟨areaIndex (0,5,8),false,(25453/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,1,5, false⟩,[281, 45, 16, 8, 281],⟨areaIndex (1,5,8),false,(76273/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,1,2, true⟩,[50, 306, 14, 322, 287, 38],⟨areaIndex (1,2,7),false,(603221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,3,5, false⟩,[51, 307, 15, 323, 325, 275, 309],⟨areaIndex (3,5,7),false,(7061/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[5, 310, 315, 56, 5],⟨areaIndex (2,3,8),false,(490777/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(490777/1000000)⟩, ⟨areaIndex (3,5,7),false,(7061/25000)⟩, ⟨areaIndex (1,2,7),false,(603221/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(76273/200000)⟩, ⟨areaIndex (0,5,8),false,(25453/62500)⟩, ⟨areaIndex (2,5,7),false,(575849/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(676777/1000000)⟩, ⟨areaIndex (0,2,5),true,(332669/1000000)⟩, ⟨areaIndex (3,5,9),false,(276511/500000)⟩,
   ⟨areaIndex (2,5,9),false,(146029/250000)⟩, ⟨areaIndex (4,5,9),true,(103971/250000)⟩, ⟨areaIndex (3,4,5),true,(323223/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[6, 311, 316, 57, 280, 9],⟨areaIndex (2,8,9),false,(450363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[7, 312, 317, 58, 281, 9],⟨areaIndex (3,8,9),false,(85563/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[8, 313, 318, 59, 280, 315, 255],⟨areaIndex (4,8,9),false,(298627/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[282, 26, 258, 271, 348, 37, 346],⟨areaIndex (0,1,7),true,(55319/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,9, true⟩,[55, 313, 266, 272, 333, 288, 44],⟨areaIndex (1,7,9),false,(331481/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,9, true⟩,[56, 314, 267, 273, 283, 4],⟨areaIndex (2,7,9),false,(341437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[11, 313, 268, 322, 13, 19],⟨areaIndex (0,5,8),true,(99897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[12, 314, 269, 323, 296, 9],⟨areaIndex (1,2,8),false,(121119/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[13, 315, 270, 324, 337, 291, 3],⟨areaIndex (1,8,9),false,(365451/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[286, 32, 321, 324, 34, 40, 31],⟨areaIndex (0,7,9),true,(62173/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,3,9, false⟩,[60, 319, 320, 325, 286, 8],⟨areaIndex (3,7,9),false,(297381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,4,9, false⟩,[61, 320, 321, 326, 324, 8],⟨areaIndex (4,7,9),false,(82463/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(82463/250000)⟩, ⟨areaIndex (3,7,9),false,(297381/1000000)⟩, ⟨areaIndex (0,7,9),true,(62173/250000)⟩,
   ⟨areaIndex (1,8,9),false,(365451/500000)⟩, ⟨areaIndex (1,2,8),false,(121119/200000)⟩, ⟨areaIndex (0,5,8),true,(99897/1000000)⟩,
   ⟨areaIndex (2,7,9),false,(341437/1000000)⟩, ⟨areaIndex (1,7,9),false,(331481/500000)⟩, ⟨areaIndex (0,1,7),true,(55319/250000)⟩,
   ⟨areaIndex (4,8,9),false,(298627/500000)⟩, ⟨areaIndex (3,8,9),false,(85563/200000)⟩, ⟨areaIndex (2,8,9),false,(450363/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 0,[8, 348, 337],⟨areaIndex (0,1,4),true,(101819/250000)⟩⟩, .regular ⟨.polynomial 38,[31, 6, 324],⟨areaIndex (0,3,5),true,(77621/200000)⟩⟩,
   .regular ⟨.polynomial 25,[349, 7, 63],⟨areaIndex (0,4,5),true,(332679/1000000)⟩⟩, .regular ⟨.polynomial 44,[351, 5, 323],⟨areaIndex (0,4,9),true,(108673/250000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 347, 323],⟨areaIndex (0,5,7),true,(285897/1000000)⟩⟩, .regular ⟨.polynomial 27,[362, 335, 24, 347, 317],⟨areaIndex (1,2,5),true,(73207/500000)⟩⟩,
   .regular ⟨.polynomial 28,[25, 44, 357, 336, 318],⟨areaIndex (2,5,9),true,(67313/500000)⟩⟩, .regular ⟨.polynomial 29,[340, 0, 338, 337, 25],⟨areaIndex (2,4,9),true,(123861/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[361, 333, 35, 339, 301],⟨areaIndex (0,3,9),true,(105563/500000)⟩⟩, .regular ⟨.polynomial 45,[341, 334, 340, 32, 302],⟨areaIndex (3,5,9),true,(232111/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[29, 32, 7, 3, 301],⟨areaIndex (0,5,9),true,(213759/1000000)⟩⟩, .regular ⟨.polynomial 31,[30, 330, 6, 339, 28],⟨areaIndex (0,5,8),true,(49949/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(49949/500000)⟩, ⟨areaIndex (0,5,9),true,(213759/1000000)⟩, ⟨areaIndex (3,5,9),true,(232111/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(105563/500000)⟩, ⟨areaIndex (2,4,9),true,(123861/1000000)⟩, ⟨areaIndex (2,5,9),true,(67313/500000)⟩,
   ⟨areaIndex (1,2,5),true,(73207/500000)⟩, ⟨areaIndex (0,5,7),true,(285897/1000000)⟩, ⟨areaIndex (0,4,9),true,(108673/250000)⟩,
   ⟨areaIndex (0,4,5),true,(332679/1000000)⟩, ⟨areaIndex (0,3,5),true,(77621/200000)⟩, ⟨areaIndex (0,1,4),true,(101819/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 32,[6, 73, 350, 340, 303],⟨areaIndex (1,5,8),true,(99221/1000000)⟩⟩, .regular ⟨.polynomial 50,[351, 344, 35, 295, 347, 346, 31],⟨areaIndex (1,4,9),true,(26033/125000)⟩⟩,
   .regular ⟨.polynomial 9,[12, 294, 338, 366, 9, 347, 305],⟨areaIndex (0,3,7),true,(34807/200000)⟩⟩, .regular ⟨.polynomial 35,[42, 343, 341, 34, 362, 347, 306],⟨areaIndex (0,3,8),true,(48807/250000)⟩⟩,
   .regular ⟨.polynomial 51,[356, 344, 342, 10, 40, 348, 307],⟨areaIndex (1,3,8),true,(48953/200000)⟩⟩, .regular ⟨.polynomial 52,[359, 341, 355, 87, 11, 344, 308],⟨areaIndex (1,3,7),true,(160353/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[343, 285, 10, 342, 349, 53, 311],⟨areaIndex (5,7,9),true,(92831/500000)⟩⟩, .regular ⟨.polynomial 53,[344, 293, 11, 341, 350, 340, 312],⟨areaIndex (7,8,9),true,(28923/250000)⟩⟩,
   .regular ⟨.polynomial 15,[5, 368, 347],⟨areaIndex (0,3,4),true,(72007/200000)⟩⟩, .regular ⟨.polynomial 16,[368, 9, 82],⟨areaIndex (0,4,5),true,(8317/25000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 365, 341],⟨areaIndex (0,5,7),true,(142949/500000)⟩⟩, .regular ⟨.polynomial 18,[10, 52, 342],⟨areaIndex (1,5,7),true,(341827/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(341827/1000000)⟩, ⟨areaIndex (0,5,7),true,(142949/500000)⟩, ⟨areaIndex (0,4,5),true,(8317/25000)⟩,
   ⟨areaIndex (0,3,4),true,(72007/200000)⟩, ⟨areaIndex (7,8,9),true,(28923/250000)⟩, ⟨areaIndex (5,7,9),true,(92831/500000)⟩,
   ⟨areaIndex (1,3,7),true,(160353/1000000)⟩, ⟨areaIndex (1,3,8),true,(48953/200000)⟩, ⟨areaIndex (0,3,8),true,(48807/250000)⟩,
   ⟨areaIndex (0,3,7),true,(34807/200000)⟩, ⟨areaIndex (1,4,9),true,(26033/125000)⟩, ⟨areaIndex (1,5,8),true,(99221/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 43,[59, 344, 5],⟨areaIndex (4,5,9),true,(83177/200000)⟩⟩, .regular ⟨.polynomial 54,[346, 345, 5],⟨areaIndex (4,8,9),true,(75423/250000)⟩⟩,
   .regular ⟨.polynomial 48,[1],⟨areaIndex (2,5,9),false,(116823/200000)⟩⟩, .support 55 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [10, 37] ⟨areaIndex (1,8,9),true,(28481/200000)⟩,
   .regular ⟨.polynomial 23,[6],⟨areaIndex (0,2,5),true,(8317/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[346, 366, 377, 37, 0, 23, 320],⟨areaIndex (2,5,7),false,(287923/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[336, 91, 18, 377, 387, 372, 24],⟨areaIndex (1,2,8),true,(111599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,0,4, false⟩,[328, 66, 7, 368, 348, 9],⟨areaIndex (0,4,7),false,(2571/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,1,2, true⟩,[97, 353, 61, 369, 334, 36],⟨areaIndex (1,2,7),false,(30161/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,8, false⟩,[98, 354, 62, 370, 2, 96],⟨areaIndex (2,7,8),false,(77043/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,0,2, true⟩,[292, 353, 63, 21, 391, 345, 296],⟨areaIndex (0,2,8),false,(75673/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[326, 70, 302, 315, 392, 34, 390],⟨areaIndex (0,1,7),true,(44263/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(44263/200000)⟩, ⟨areaIndex (0,2,8),false,(75673/125000)⟩, ⟨areaIndex (2,7,8),false,(77043/200000)⟩,
   ⟨areaIndex (1,2,7),false,(30161/50000)⟩, ⟨areaIndex (0,4,7),false,(2571/8000)⟩, ⟨areaIndex (1,2,8),true,(111599/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(287923/500000)⟩, ⟨areaIndex (0,2,5),true,(8317/25000)⟩, ⟨areaIndex (1,8,9),true,(28481/200000)⟩,
   ⟨areaIndex (2,5,9),false,(116823/200000)⟩, ⟨areaIndex (4,8,9),true,(75423/250000)⟩, ⟨areaIndex (4,5,9),true,(83177/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,1,9, true⟩,[99, 357, 310, 316, 377, 332, 39],⟨areaIndex (1,7,9),false,(662961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,4, true⟩,[7, 356, 311, 365, 389, 343, 385],⟨areaIndex (0,4,8),false,(381179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[8, 357, 312, 366, 9, 15],⟨areaIndex (0,5,8),true,(99901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,7, false⟩,[9, 358, 313, 367, 319, 324],⟨areaIndex (4,7,8),false,(117357/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[329, 75, 364, 367, 31, 36, 29],⟨areaIndex (0,7,9),true,(62181/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[330, 76, 365, 368, 323, 383, 35],⟨areaIndex (1,2,7),true,(15121/125000)⟩⟩,
   .regular ⟨.polynomial 0,[6, 390, 379],⟨areaIndex (0,1,4),true,(81463/200000)⟩⟩, .regular ⟨.polynomial 38,[27, 4, 366],⟨areaIndex (0,3,5),true,(388129/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[391, 5, 105],⟨areaIndex (0,4,5),true,(332683/1000000)⟩⟩, .regular ⟨.polynomial 44,[393, 4, 365],⟨areaIndex (0,4,9),true,(108681/250000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 389, 365],⟨areaIndex (0,5,7),true,(285901/1000000)⟩⟩, .regular ⟨.polynomial 27,[404, 377, 18, 389, 359],⟨areaIndex (1,2,5),true,(9151/62500)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(9151/62500)⟩, ⟨areaIndex (0,5,7),true,(285901/1000000)⟩, ⟨areaIndex (0,4,9),true,(108681/250000)⟩,
   ⟨areaIndex (0,4,5),true,(332683/1000000)⟩, ⟨areaIndex (0,3,5),true,(388129/1000000)⟩, ⟨areaIndex (0,1,4),true,(81463/200000)⟩,
   ⟨areaIndex (1,2,7),true,(15121/125000)⟩, ⟨areaIndex (0,7,9),true,(62181/250000)⟩, ⟨areaIndex (4,7,8),false,(117357/500000)⟩,
   ⟨areaIndex (0,5,8),true,(99901/1000000)⟩, ⟨areaIndex (0,4,8),false,(381179/1000000)⟩, ⟨areaIndex (1,7,9),false,(662961/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 28,[19, 40, 399, 378, 360],⟨areaIndex (2,5,9),true,(33657/250000)⟩⟩, .regular ⟨.polynomial 29,[382, 0, 380, 379, 67],⟨areaIndex (2,4,9),true,(61931/500000)⟩⟩,
   .regular ⟨.polynomial 41,[403, 375, 29, 381, 343],⟨areaIndex (0,3,9),true,(211131/1000000)⟩⟩, .regular ⟨.polynomial 42,[22, 26, 6, 2, 342],⟨areaIndex (0,5,9),true,(106883/500000)⟩⟩,
   .regular ⟨.polynomial 9,[8, 332, 376, 404, 5, 385, 343],⟨areaIndex (0,3,7),true,(174039/1000000)⟩⟩, .regular ⟨.polynomial 35,[32, 381, 379, 24, 400, 385, 344],⟨areaIndex (0,3,8),true,(195233/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[1, 402, 381],⟨areaIndex (0,3,4),true,(360039/1000000)⟩⟩, .regular ⟨.polynomial 23,[10],⟨areaIndex (0,2,5),true,(332683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[362, 117, 17, 403, 413, 398, 8],⟨areaIndex (1,2,8),true,(279/2500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[354, 92, 33, 394, 398, 7, 8],⟨areaIndex (2,7,9),true,(13729/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[355, 119, 45, 82, 399, 8, 9],⟨areaIndex (2,8,9),true,(1411/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,0,8, false⟩,[124, 380, 88, 396, 374, 21],⟨areaIndex (0,7,8),false,(172101/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,7,8),false,(172101/500000)⟩, ⟨areaIndex (2,8,9),true,(1411/12500)⟩, ⟨areaIndex (2,7,9),true,(13729/125000)⟩,
   ⟨areaIndex (1,2,8),true,(279/2500)⟩, ⟨areaIndex (0,2,5),true,(332683/1000000)⟩, ⟨areaIndex (0,3,4),true,(360039/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(195233/1000000)⟩, ⟨areaIndex (0,3,7),true,(174039/1000000)⟩, ⟨areaIndex (0,5,9),true,(106883/500000)⟩,
   ⟨areaIndex (0,3,9),true,(211131/1000000)⟩, ⟨areaIndex (2,4,9),true,(61931/500000)⟩, ⟨areaIndex (2,5,9),true,(33657/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[351, 95, 327, 340, 417, 17, 415],⟨areaIndex (0,1,7),true,(221331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,2, false⟩,[352, 122, 389, 329, 413, 5],⟨areaIndex (0,2,8),true,(54671/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,8,9, true⟩,[125, 383, 336, 342, 3, 71],⟨areaIndex (7,8,9),false,(15037/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[33, 382, 337, 391, 7, 16],⟨areaIndex (0,5,8),true,(49951/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[353, 99, 388, 391, 417, 416, 8],⟨areaIndex (0,2,7),true,(49153/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[354, 100, 389, 392, 14, 19, 13],⟨areaIndex (0,7,9),true,(124367/500000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 414, 403],⟨areaIndex (0,1,4),true,(407331/1000000)⟩⟩, .regular ⟨.polynomial 38,[13, 3, 390],⟨areaIndex (0,3,5),true,(77627/200000)⟩⟩,
   .regular ⟨.polynomial 25,[415, 4, 129],⟨areaIndex (0,4,5),true,(83171/250000)⟩⟩, .regular ⟨.polynomial 44,[417, 3, 389],⟨areaIndex (0,4,9),true,(217367/500000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 413, 389],⟨areaIndex (0,5,7),true,(142951/500000)⟩⟩, .regular ⟨.polynomial 56,[428, 16, 4, 424, 383],⟨areaIndex (0,1,3),true,(49547/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(49547/250000)⟩, ⟨areaIndex (0,5,7),true,(142951/500000)⟩, ⟨areaIndex (0,4,9),true,(217367/500000)⟩,
   ⟨areaIndex (0,4,5),true,(83171/250000)⟩, ⟨areaIndex (0,3,5),true,(77627/200000)⟩, ⟨areaIndex (0,1,4),true,(407331/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(124367/500000)⟩, ⟨areaIndex (0,2,7),true,(49153/125000)⟩, ⟨areaIndex (0,5,8),true,(49951/500000)⟩,
   ⟨areaIndex (7,8,9),false,(15037/40000)⟩, ⟨areaIndex (0,2,8),true,(54671/250000)⟩, ⟨areaIndex (0,1,7),true,(221331/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 27,[429, 402, 16, 414, 384],⟨areaIndex (1,2,5),true,(146417/1000000)⟩⟩, .regular ⟨.polynomial 28,[17, 23, 424, 403, 385],⟨areaIndex (2,5,9),true,(134629/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[427, 399, 19, 405, 367],⟨areaIndex (0,3,9),true,(52783/250000)⟩⟩, .regular ⟨.polynomial 42,[19, 50, 6, 1, 366],⟨areaIndex (0,5,9),true,(26721/125000)⟩⟩,
   .regular ⟨.polynomial 9,[8, 356, 400, 428, 5, 409, 367],⟨areaIndex (0,3,7),true,(4351/25000)⟩⟩, .regular ⟨.polynomial 35,[22, 405, 403, 21, 424, 409, 368],⟨areaIndex (0,3,8),true,(39047/200000)⟩⟩,
   .regular ⟨.polynomial 57,[425, 4, 52, 22, 8, 406, 369],⟨areaIndex (0,8,9),true,(178953/1000000)⟩⟩, .regular ⟨.polynomial 58,[421, 60, 417, 21, 6, 399, 370],⟨areaIndex (1,7,9),true,(144531/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[3, 428, 407],⟨areaIndex (0,3,4),true,(9001/25000)⟩⟩, .regular ⟨.polynomial 59,[3, 17, 404],⟨areaIndex (0,3,5),true,(388137/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[1],⟨areaIndex (0,1,3),false,(15999/25000)⟩⟩, .regular ⟨.polynomial 61,[16],⟨areaIndex (1,3,4),false,(592669/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(592669/1000000)⟩, ⟨areaIndex (0,1,3),false,(15999/25000)⟩, ⟨areaIndex (0,3,5),true,(388137/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(9001/25000)⟩, ⟨areaIndex (1,7,9),true,(144531/1000000)⟩, ⟨areaIndex (0,8,9),true,(178953/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(39047/200000)⟩, ⟨areaIndex (0,3,7),true,(4351/25000)⟩, ⟨areaIndex (0,5,9),true,(26721/125000)⟩,
   ⟨areaIndex (0,3,9),true,(52783/250000)⟩, ⟨areaIndex (2,5,9),true,(134629/1000000)⟩, ⟨areaIndex (1,2,5),true,(146417/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 23,[15],⟨areaIndex (0,2,5),true,(83171/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,0,3, true⟩,[402, 422, 433, 24, 13, 394],⟨areaIndex (0,3,7),false,(14671/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[403, 423, 434, 25, 1, 13, 377],⟨areaIndex (2,5,7),false,(115169/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,5,9, true⟩,[404, 424, 435, 26, 11, 421, 352],⟨areaIndex (5,7,9),false,(523717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[379, 123, 355, 368, 445, 21, 443],⟨areaIndex (0,1,7),true,(110669/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[380, 150, 417, 357, 446, 22, 444],⟨areaIndex (0,1,8),true,(1589/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,4, true⟩,[3, 409, 364, 418, 442, 396, 438],⟨areaIndex (0,4,8),false,(190589/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,9, true⟩,[4, 410, 365, 419, 442, 395, 351],⟨areaIndex (0,8,9),false,(339529/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[5, 411, 366, 420, 393, 59],⟨areaIndex (1,2,8),false,(605593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[6, 412, 367, 421, 434, 388, 56],⟨areaIndex (1,8,9),false,(7309/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,5, false⟩,[7, 413, 368, 422, 7],⟨areaIndex (2,5,8),false,(319041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[384, 130, 419, 422, 20, 25, 19],⟨areaIndex (0,7,9),true,(248737/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(248737/1000000)⟩, ⟨areaIndex (2,5,8),false,(319041/1000000)⟩, ⟨areaIndex (1,8,9),false,(7309/10000)⟩,
   ⟨areaIndex (1,2,8),false,(605593/1000000)⟩, ⟨areaIndex (0,8,9),false,(339529/500000)⟩, ⟨areaIndex (0,4,8),false,(190589/500000)⟩,
   ⟨areaIndex (0,1,8),true,(1589/12500)⟩, ⟨areaIndex (0,1,7),true,(110669/500000)⟩, ⟨areaIndex (5,7,9),false,(523717/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(115169/200000)⟩, ⟨areaIndex (0,3,7),false,(14671/31250)⟩, ⟨areaIndex (0,2,5),true,(83171/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,1,3, true⟩,[158, 417, 418, 423, 12, 162],⟨areaIndex (1,3,7),false,(33019/62500)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(33019/62500)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(466605506367/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(49547/250000)⟩,
   ⟨areaIndex (0,1,3),false,(15999/25000)⟩, ⟨areaIndex (0,1,4),true,(407331/1000000)⟩, ⟨areaIndex (0,1,4),false,(362952122247/500000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(111936005181/250000000000)⟩, ⟨areaIndex (0,1,7),true,(110669/500000)⟩,
   ⟨areaIndex (0,1,7),false,(107981/200000)⟩, ⟨areaIndex (0,1,8),true,(1589/12500)⟩, ⟨areaIndex (0,1,8),false,(213157019559/500000000000)⟩,
   ⟨areaIndex (0,1,9),true,(53392213441/500000000000)⟩, ⟨areaIndex (0,1,9),false,(3783940109/6250000000)⟩, ⟨areaIndex (0,2,3),true,(20915903/62500000)⟩,
   ⟨areaIndex (0,2,3),false,(740725945307/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,4),false,(856753/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(83171/250000)⟩, ⟨areaIndex (0,2,5),false,(187696590487/250000000000)⟩, ⟨areaIndex (0,2,7),true,(49153/125000)⟩,
   ⟨areaIndex (0,2,7),false,(625311/1000000)⟩, ⟨areaIndex (0,2,8),true,(54671/250000)⟩, ⟨areaIndex (0,2,8),false,(75673/125000)⟩,
   ⟨areaIndex (0,2,9),true,(6676635371/62500000000)⟩, ⟨areaIndex (0,2,9),false,(12893609/25000000)⟩, ⟨areaIndex (0,3,4),true,(9001/25000)⟩,
   ⟨areaIndex (0,3,4),false,(41584097/62500000)⟩, ⟨areaIndex (0,3,5),true,(388137/1000000)⟩, ⟨areaIndex (0,3,5),false,(219079/250000)⟩,
   ⟨areaIndex (0,3,7),true,(4351/25000)⟩, ⟨areaIndex (0,3,7),false,(14671/31250)⟩, ⟨areaIndex (0,3,8),true,(39047/200000)⟩,
   ⟨areaIndex (0,3,8),false,(58949/100000)⟩, ⟨areaIndex (0,3,9),true,(52783/250000)⟩, ⟨areaIndex (0,3,9),false,(127377/200000)⟩,
   ⟨areaIndex (0,4,5),true,(83171/250000)⟩, ⟨areaIndex (0,4,5),false,(187696590487/250000000000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),false,(2571/8000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(190589/500000)⟩,
   ⟨areaIndex (0,4,9),true,(217367/500000)⟩, ⟨areaIndex (0,4,9),false,(438133363/500000000)⟩, ⟨areaIndex (0,5,7),true,(142951/500000)⟩,
   ⟨areaIndex (0,5,7),false,(307887/500000)⟩, ⟨areaIndex (0,5,8),true,(49951/500000)⟩, ⟨areaIndex (0,5,8),false,(25453/62500)⟩,
   ⟨areaIndex (0,5,9),true,(26721/125000)⟩, ⟨areaIndex (0,5,9),false,(219079/250000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),false,(172101/500000)⟩, ⟨areaIndex (0,7,9),true,(248737/1000000)⟩, ⟨areaIndex (0,7,9),false,(638059/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(178953/1000000)⟩, ⟨areaIndex (0,8,9),false,(339529/500000)⟩, ⟨areaIndex (1,2,3),true,(24793/250000)⟩,
   ⟨areaIndex (1,2,3),false,(1784240379/3125000000)⟩, ⟨areaIndex (1,2,4),true,(183061/1000000)⟩, ⟨areaIndex (1,2,4),false,(750627/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(146417/1000000)⟩, ⟨areaIndex (1,2,5),false,(750627/1000000)⟩, ⟨areaIndex (1,2,7),true,(15121/125000)⟩,
   ⟨areaIndex (1,2,7),false,(30161/50000)⟩, ⟨areaIndex (1,2,8),true,(279/2500)⟩, ⟨areaIndex (1,2,8),false,(605593/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(352089851247/1000000000000)⟩, ⟨areaIndex (1,3,4),true,(706315747/3125000000)⟩,
   ⟨areaIndex (1,3,4),false,(592669/1000000)⟩, ⟨areaIndex (1,3,5),true,(117862717997/250000000000)⟩, ⟨areaIndex (1,3,5),false,(380702219/390625000)⟩,
   ⟨areaIndex (1,3,7),true,(160353/1000000)⟩, ⟨areaIndex (1,3,7),false,(33019/62500)⟩, ⟨areaIndex (1,3,8),true,(48953/200000)⟩,
   ⟨areaIndex (1,3,8),false,(2166/3125)⟩, ⟨areaIndex (1,3,9),true,(98833/1000000)⟩, ⟨areaIndex (1,3,9),false,(56929494249/100000000000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,4,5),false,(856753/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),false,(283413/1000000)⟩, ⟨areaIndex (1,4,8),true,(167803/500000)⟩, ⟨areaIndex (1,4,8),false,(141269/250000)⟩,
   ⟨areaIndex (1,4,9),true,(26033/125000)⟩, ⟨areaIndex (1,4,9),false,(82112165313/100000000000)⟩, ⟨areaIndex (1,5,7),true,(341827/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(625311/1000000)⟩, ⟨areaIndex (1,5,8),true,(99221/1000000)⟩, ⟨areaIndex (1,5,8),false,(76273/200000)⟩,
   ⟨areaIndex (1,5,9),true,(49093759221/200000000000)⟩, ⟨areaIndex (1,5,9),false,(471826783843/500000000000)⟩, ⟨areaIndex (1,7,8),true,(74803/500000)⟩,
   ⟨areaIndex (1,7,8),false,(94769/250000)⟩, ⟨areaIndex (1,7,9),true,(144531/1000000)⟩, ⟨areaIndex (1,7,9),false,(662961/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(28481/200000)⟩, ⟨areaIndex (1,8,9),false,(7309/10000)⟩, ⟨areaIndex (2,3,4),true,(143247/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),true,(110124438119/250000000000)⟩, ⟨areaIndex (2,3,5),false,(676777/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(153807/1000000)⟩, ⟨areaIndex (2,3,7),false,(43809/125000)⟩, ⟨areaIndex (2,3,8),true,(237979/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(490777/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(19488681/100000000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,5),false,(856753/1000000)⟩, ⟨areaIndex (2,4,7),true,(22473/200000)⟩,
   ⟨areaIndex (2,4,7),false,(321961/1000000)⟩, ⟨areaIndex (2,4,8),true,(369169/1000000)⟩, ⟨areaIndex (2,4,8),false,(300803/500000)⟩,
   ⟨areaIndex (2,4,9),true,(61931/500000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,5,7),true,(87451/250000)⟩,
   ⟨areaIndex (2,5,7),false,(115169/200000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(319041/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(134629/1000000)⟩, ⟨areaIndex (2,5,9),false,(116823/200000)⟩, ⟨areaIndex (2,7,8),true,(40951/250000)⟩,
   ⟨areaIndex (2,7,8),false,(77043/200000)⟩, ⟨areaIndex (2,7,9),true,(13729/125000)⟩, ⟨areaIndex (2,7,9),false,(341437/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(1411/12500)⟩, ⟨areaIndex (2,8,9),false,(450363/1000000)⟩, ⟨areaIndex (3,4,5),true,(323223/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(139875561881/250000000000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),false,(261783/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,8),false,(447783/1000000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(2845079557/12500000000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(7061/25000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(27661/100000)⟩, ⟨areaIndex (3,5,9),true,(232111/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(276511/500000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),false,(258139/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(27811/250000)⟩, ⟨areaIndex (3,7,9),false,(297381/1000000)⟩, ⟨areaIndex (3,8,9),true,(157121/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(85563/200000)⟩, ⟨areaIndex (4,5,7),true,(137223/1000000)⟩, ⟨areaIndex (4,5,7),false,(373503/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(69891/500000)⟩, ⟨areaIndex (4,5,8),false,(49323/125000)⟩, ⟨areaIndex (4,5,9),true,(83177/200000)⟩,
   ⟨areaIndex (4,5,9),false,(156649/200000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),false,(117357/500000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),false,(82463/250000)⟩, ⟨areaIndex (4,8,9),true,(75423/250000)⟩,
   ⟨areaIndex (4,8,9),false,(298627/500000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),false,(30689/125000)⟩,
   ⟨areaIndex (5,7,9),true,(92831/500000)⟩, ⟨areaIndex (5,7,9),false,(523717/1000000)⟩, ⟨areaIndex (7,8,9),true,(28923/250000)⟩,
   ⟨areaIndex (7,8,9),false,(15037/40000)⟩]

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
  have hsub : exported.all (state32.contains) = true := by decide +kernel
  intro e he
  exact hb33 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmppmpStage1
