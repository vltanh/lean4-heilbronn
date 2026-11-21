module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmpppmm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmpppmmStage2

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((11943/50000),(341743/500000)), ((122179/1000000),(201211/500000)), ((148243/250000),(44073/50000)), ((308721/500000),(907/1000)), ((148243/250000),(44073/50000)), ((308721/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((171629/500000),(39423/50000)), ((30621/250000),(33649/62500)), ((122179/1000000),(268843/500000)), ((235511/500000),(27953/31250)), ((75043/100000),(1)), ((30621/250000),(66461/125000))]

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
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(80772601/100000000)⟩, ⟨areaIndex (2,5,9),false,(22572003023/31250000000)⟩, ⟨areaIndex (2,4,5),false,(44073/50000)⟩,
   ⟨areaIndex (2,3,5),false,(236213401/250000000)⟩, ⟨areaIndex (1,2,4),false,(759281/1000000)⟩, ⟨areaIndex (0,5,9),false,(38057/50000)⟩,
   ⟨areaIndex (0,4,5),false,(1677286161/2500000000)⟩, ⟨areaIndex (0,3,5),false,(38057/50000)⟩, ⟨areaIndex (0,3,4),false,(67081434287/125000000000)⟩,
   ⟨areaIndex (0,2,9),false,(74184254543/125000000000)⟩, ⟨areaIndex (0,2,3),false,(22012616261/25000000000)⟩, ⟨areaIndex (0,1,9),false,(332469736079/500000000000)⟩,
   ⟨areaIndex (0,1,4),false,(182459441617/250000000000)⟩, ⟨areaIndex (0,1,3),false,(193358237727/250000000000)⟩, ⟨areaIndex (0,1,2),false,(259478966783/500000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(5927/50000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(308721/500000)⟩, ⟨areaIndex (1,3,4),true,(81545267/500000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(1176535731/10000000000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(7826653033/25000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(2987383739/25000000000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(148243/250000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (80772601/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (22572003023/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (44073/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (236213401/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (759281/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (38057/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (1677286161/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (38057/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (67081434287/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (74184254543/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (22012616261/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (332469736079/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (182459441617/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (193358237727/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (259478966783/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (5927/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (308721/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (81545267/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (1176535731/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (7826653033/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (2987383739/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (148243/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 0 7 2 3 5 9

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 9 2 4 7 8

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 4 3 5 8 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 5 0 3 4 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 5 1 3 4 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 3 5 2 4 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 9 0 1 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,4,7,8)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (2,5,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (3,5,8,9)

def clause16 : Clause := [(relation16.index facts false).getD []]

def terms17 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation22 : Relation := .fan (2,3,8) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (2,4,8) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,5,9) 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (3,5,9) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 4 8 2 3 5 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 7 9 0 2 3 5

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,2,7,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (4,5,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,3,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def terms36 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .six 7 9 2 3 4 5

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (2,3,5,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,8,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 0 4 2 3 5 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 2 5 0 4 7 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,2,3,7)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,2,3,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   clause17_holds S hbox hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   clause36_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 46, 37],⟨areaIndex (0,1,7),false,(23947/50000)⟩⟩, .regular ⟨.polynomial 1,[3, 29, 17],⟨areaIndex (2,4,8),false,(34773/50000)⟩⟩,
   .regular ⟨.polynomial 2,[61, 53, 60, 58, 14],⟨areaIndex (0,2,5),true,(111111/1000000)⟩⟩, .regular ⟨.polynomial 3,[39, 30, 35, 34, 6],⟨areaIndex (2,4,9),true,(103311/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[35, 30, 34, 32, 2],⟨areaIndex (2,5,7),true,(105241/1000000)⟩⟩, .regular ⟨.polynomial 5,[40, 20, 32, 24, 5],⟨areaIndex (2,5,8),true,(112029/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[41, 52, 24, 61, 38, 54, 7],⟨areaIndex (0,3,7),true,(34313/250000)⟩⟩, .regular ⟨.polynomial 7,[37, 52, 33, 56, 36, 53, 16],⟨areaIndex (4,7,8),true,(13419/125000)⟩⟩,
   .regular ⟨.polynomial 8,[27, 4, 23, 44, 26, 37, 10],⟨areaIndex (3,8,9),true,(22343/200000)⟩⟩, .regular ⟨.polynomial 9,[62, 3, 30, 6, 59, 44, 11],⟨areaIndex (0,3,8),true,(100131/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[51, 5, 32, 54, 49, 41, 13],⟨areaIndex (1,4,7),true,(49027/500000)⟩⟩, .regular ⟨.polynomial 11,[40, 29, 35, 34, 7, 30, 14],⟨areaIndex (4,8,9),true,(60007/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(60007/500000)⟩, ⟨areaIndex (1,4,7),true,(49027/500000)⟩, ⟨areaIndex (0,3,8),true,(100131/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(22343/200000)⟩, ⟨areaIndex (4,7,8),true,(13419/125000)⟩, ⟨areaIndex (0,3,7),true,(34313/250000)⟩,
   ⟨areaIndex (2,5,8),true,(112029/1000000)⟩, ⟨areaIndex (2,5,7),true,(105241/1000000)⟩, ⟨areaIndex (2,4,9),true,(103311/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(111111/1000000)⟩, ⟨areaIndex (2,4,8),false,(34773/50000)⟩, ⟨areaIndex (0,1,7),false,(23947/50000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[52, 58, 64, 49, 70, 29, 25],⟨areaIndex (5,7,9),true,(118973/1000000)⟩⟩, .regular ⟨.polynomial 13,[3, 60, 32],⟨areaIndex (0,3,5),true,(286131/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[44, 40, 6],⟨areaIndex (2,4,8),true,(36669/125000)⟩⟩, .regular ⟨.polynomial 15,[10, 40, 2],⟨areaIndex (2,5,9),true,(158607/500000)⟩⟩,
   .regular ⟨.polynomial 16,[35, 7, 31],⟨areaIndex (3,5,9),true,(59543/200000)⟩⟩, .regular ⟨.polynomial 17,[1],⟨areaIndex (4,5,9),false,(341393/500000)⟩⟩,
   .regular ⟨.polynomial 18,[69],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 19,[42],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[31, 57, 66, 77, 73, 61, 40],⟨areaIndex (3,4,7),true,(26627/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[30, 46, 67, 76, 7, 56, 4],⟨areaIndex (3,5,7),true,(351861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[31, 47, 68, 77, 72, 7, 10],⟨areaIndex (4,7,8),true,(128629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[32, 48, 69, 78, 70, 17, 38],⟨areaIndex (5,7,8),true,(95981/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(95981/1000000)⟩, ⟨areaIndex (4,7,8),true,(128629/1000000)⟩, ⟨areaIndex (3,5,7),true,(351861/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(26627/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (4,5,9),false,(341393/500000)⟩, ⟨areaIndex (3,5,9),true,(59543/200000)⟩, ⟨areaIndex (2,5,9),true,(158607/500000)⟩,
   ⟨areaIndex (2,4,8),true,(36669/125000)⟩, ⟨areaIndex (0,3,5),true,(286131/1000000)⟩, ⟨areaIndex (5,7,9),true,(118973/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[30, 40, 71, 74, 17, 3, 2],⟨areaIndex (3,7,8),true,(144779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[29, 55, 14, 68, 63, 57, 45],⟨areaIndex (3,7,9),true,(57891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[6, 45, 20, 59, 62, 28],⟨areaIndex (2,4,8),false,(667563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[29, 43, 21, 12, 59, 47, 10],⟨areaIndex (3,8,9),true,(161129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[1, 5, 54, 58, 59, 22],⟨areaIndex (2,5,7),true,(11229/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[11, 44, 17, 45, 85, 10, 83],⟨areaIndex (0,2,8),true,(64353/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[12, 45, 18, 46, 32, 26],⟨areaIndex (2,4,8),false,(627267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[13, 46, 19, 47, 62, 15],⟨areaIndex (2,5,8),true,(68867/500000)⟩⟩,
   .regular ⟨.polynomial 20,[58, 8],⟨areaIndex (2,3,5),true,(695831/1000000)⟩⟩, .regular ⟨.polynomial 21,[59, 9],⟨areaIndex (2,4,5),true,(695831/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[68, 60, 9],⟨areaIndex (2,3,8),true,(330779/1000000)⟩⟩, .regular ⟨.polynomial 23,[65, 61, 12],⟨areaIndex (2,4,8),true,(314629/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(314629/1000000)⟩, ⟨areaIndex (2,3,8),true,(330779/1000000)⟩, ⟨areaIndex (2,4,5),true,(695831/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(695831/1000000)⟩, ⟨areaIndex (2,5,8),true,(68867/500000)⟩, ⟨areaIndex (2,4,8),false,(627267/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(64353/200000)⟩, ⟨areaIndex (2,5,7),true,(11229/100000)⟩, ⟨areaIndex (3,8,9),true,(161129/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(667563/1000000)⟩, ⟨areaIndex (3,7,9),true,(57891/500000)⟩, ⟨areaIndex (3,7,8),true,(144779/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 24,[7, 61, 23],⟨areaIndex (2,5,9),true,(324263/1000000)⟩⟩, .regular ⟨.polynomial 25,[56, 9, 52],⟨areaIndex (3,5,9),true,(347129/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[94, 64, 8, 68, 7],⟨areaIndex (0,2,7),true,(6781/50000)⟩⟩, .regular ⟨.polynomial 3,[75, 2, 71, 5, 19],⟨areaIndex (2,4,9),true,(113727/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 66, 70, 8, 9],⟨areaIndex (2,5,7),true,(61793/500000)⟩⟩, .regular ⟨.polynomial 27,[7, 56, 4, 57, 23],⟨areaIndex (2,5,8),true,(138943/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[95, 0, 63, 23, 92, 9, 44],⟨areaIndex (0,3,8),true,(121687/1000000)⟩⟩, .regular ⟨.polynomial 28,[5, 7, 6, 64, 75, 59, 23],⟨areaIndex (4,8,9),true,(163199/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[11, 90, 30, 69, 25, 18, 54],⟨areaIndex (5,7,9),true,(140403/1000000)⟩⟩, .regular ⟨.polynomial 30,[6, 91, 70],⟨areaIndex (0,2,9),true,(16081/50000)⟩⟩,
   .regular ⟨.polynomial 13,[3, 93, 65],⟨areaIndex (0,3,5),true,(307687/1000000)⟩⟩, .regular ⟨.polynomial 15,[6, 72, 2],⟨areaIndex (2,5,9),true,(356989/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(356989/1000000)⟩, ⟨areaIndex (0,3,5),true,(307687/1000000)⟩, ⟨areaIndex (0,2,9),true,(16081/50000)⟩,
   ⟨areaIndex (5,7,9),true,(140403/1000000)⟩, ⟨areaIndex (4,8,9),true,(163199/1000000)⟩, ⟨areaIndex (0,3,8),true,(121687/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(138943/1000000)⟩, ⟨areaIndex (2,5,7),true,(61793/500000)⟩, ⟨areaIndex (2,4,9),true,(113727/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(6781/50000)⟩, ⟨areaIndex (3,5,9),true,(347129/1000000)⟩, ⟨areaIndex (2,5,9),true,(324263/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[64, 4, 63],⟨areaIndex (4,5,9),true,(349199/1000000)⟩⟩, .regular ⟨.polynomial 17,[1],⟨areaIndex (4,5,9),false,(643011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[59, 75, 96, 11, 7, 15, 22],⟨areaIndex (3,7,8),true,(32693/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[60, 76, 97, 12, 102, 17, 2],⟨areaIndex (4,5,7),true,(360361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[61, 77, 98, 13, 102, 16, 8],⟨areaIndex (4,7,8),true,(35943/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[62, 78, 99, 14, 100, 11, 68],⟨areaIndex (5,7,8),true,(100199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[56, 2, 13, 84, 86, 74, 16],⟨areaIndex (3,7,9),true,(29953/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[57, 71, 13, 19, 87, 75, 17],⟨areaIndex (3,8,9),true,(45927/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[25, 3, 82, 86, 22, 14],⟨areaIndex (2,5,7),true,(24753/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[7, 72, 13, 73, 113, 38, 11],⟨areaIndex (0,2,8),true,(165287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[8, 73, 14, 74, 60, 18],⟨areaIndex (2,4,8),false,(610037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[9, 74, 15, 75, 25, 11],⟨areaIndex (2,5,8),true,(152271/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(152271/1000000)⟩, ⟨areaIndex (2,4,8),false,(610037/1000000)⟩, ⟨areaIndex (0,2,8),true,(165287/500000)⟩,
   ⟨areaIndex (2,5,7),true,(24753/200000)⟩, ⟨areaIndex (3,8,9),true,(45927/250000)⟩, ⟨areaIndex (3,7,9),true,(29953/250000)⟩,
   ⟨areaIndex (5,7,8),true,(100199/1000000)⟩, ⟨areaIndex (4,7,8),true,(35943/250000)⟩, ⟨areaIndex (4,5,7),true,(360361/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(32693/200000)⟩, ⟨areaIndex (4,5,9),false,(643011/1000000)⟩, ⟨areaIndex (4,5,9),true,(349199/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 20,[86, 6],⟨areaIndex (2,3,5),true,(700049/1000000)⟩⟩, .regular ⟨.polynomial 21,[87, 7],⟨areaIndex (2,4,5),true,(700049/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[96, 88, 11],⟨areaIndex (2,3,8),true,(69893/200000)⟩⟩, .regular ⟨.polynomial 23,[93, 89, 10],⟨areaIndex (2,4,8),true,(82443/250000)⟩⟩,
   .regular ⟨.polynomial 24,[7, 89, 19],⟨areaIndex (2,5,9),true,(22323/62500)⟩⟩, .regular ⟨.polynomial 25,[84, 9, 80],⟨areaIndex (3,5,9),true,(92427/250000)⟩⟩,
   .regular ⟨.polynomial 26,[122, 92, 8, 96, 7],⟨areaIndex (0,2,7),true,(70397/500000)⟩⟩, .regular ⟨.polynomial 3,[103, 2, 99, 5, 47],⟨areaIndex (2,4,9),true,(5923/50000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 94, 98, 8, 9],⟨areaIndex (2,5,7),true,(25987/200000)⟩⟩, .regular ⟨.polynomial 27,[7, 84, 4, 85, 19],⟨areaIndex (2,5,8),true,(152907/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[123, 0, 91, 51, 120, 9, 72],⟨areaIndex (0,3,8),true,(4961/40000)⟩⟩, .regular ⟨.polynomial 28,[5, 7, 6, 92, 103, 87, 51],⟨areaIndex (4,8,9),true,(90289/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(90289/500000)⟩, ⟨areaIndex (0,3,8),true,(4961/40000)⟩, ⟨areaIndex (2,5,8),true,(152907/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(25987/200000)⟩, ⟨areaIndex (2,4,9),true,(5923/50000)⟩, ⟨areaIndex (0,2,7),true,(70397/500000)⟩,
   ⟨areaIndex (3,5,9),true,(92427/250000)⟩, ⟨areaIndex (2,5,9),true,(22323/62500)⟩, ⟨areaIndex (2,4,8),true,(82443/250000)⟩,
   ⟨areaIndex (2,3,8),true,(69893/200000)⟩, ⟨areaIndex (2,4,5),true,(700049/1000000)⟩, ⟨areaIndex (2,3,5),true,(700049/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 29,[11, 118, 25, 97, 53, 17, 82],⟨areaIndex (5,7,9),true,(72201/500000)⟩⟩, .regular ⟨.polynomial 30,[6, 119, 98],⟨areaIndex (0,2,9),true,(163397/500000)⟩⟩,
   .regular ⟨.polynomial 13,[3, 121, 93],⟨areaIndex (0,3,5),true,(12401/40000)⟩⟩, .regular ⟨.polynomial 15,[6, 100, 2],⟨areaIndex (2,5,9),true,(367337/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[92, 4, 91],⟨areaIndex (4,5,9),true,(183289/500000)⟩⟩, .regular ⟨.polynomial 17,[1],⟨areaIndex (4,5,9),false,(632663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[87, 103, 124, 11, 7, 15, 22],⟨areaIndex (3,7,8),true,(173511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[88, 104, 125, 12, 130, 17, 2],⟨areaIndex (4,5,7),true,(91439/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[89, 105, 126, 13, 130, 16, 8],⟨areaIndex (4,7,8),true,(150879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[90, 106, 127, 14, 128, 11, 96],⟨areaIndex (5,7,8),true,(102387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[84, 2, 13, 112, 114, 102, 16],⟨areaIndex (3,7,9),true,(61097/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[85, 99, 13, 19, 115, 103, 17],⟨areaIndex (3,8,9),true,(98261/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(98261/500000)⟩, ⟨areaIndex (3,7,9),true,(61097/500000)⟩, ⟨areaIndex (5,7,8),true,(102387/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(150879/1000000)⟩, ⟨areaIndex (4,5,7),true,(91439/250000)⟩, ⟨areaIndex (3,7,8),true,(173511/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(632663/1000000)⟩, ⟨areaIndex (4,5,9),true,(183289/500000)⟩, ⟨areaIndex (2,5,9),true,(367337/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(12401/40000)⟩, ⟨areaIndex (0,2,9),true,(163397/500000)⟩, ⟨areaIndex (5,7,9),true,(72201/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[25, 3, 110, 114, 22, 14],⟨areaIndex (2,5,7),true,(8127/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[7, 100, 13, 101, 141, 66, 11],⟨areaIndex (0,2,8),true,(166089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[8, 101, 14, 102, 88, 18],⟨areaIndex (2,4,8),false,(302451/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[9, 102, 15, 103, 25, 11],⟨areaIndex (2,5,8),true,(156903/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[114, 6],⟨areaIndex (2,3,5),true,(702237/1000000)⟩⟩, .regular ⟨.polynomial 21,[115, 7],⟨areaIndex (2,4,5),true,(702237/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[124, 116, 11],⟨areaIndex (2,3,8),true,(359511/1000000)⟩⟩, .regular ⟨.polynomial 23,[121, 117, 10],⟨areaIndex (2,4,8),true,(336879/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[7, 117, 19],⟨areaIndex (2,5,9),true,(183717/500000)⟩⟩, .regular ⟨.polynomial 25,[112, 9, 108],⟨areaIndex (3,5,9),true,(191261/500000)⟩⟩,
   .regular ⟨.polynomial 26,[150, 120, 8, 124, 7],⟨areaIndex (0,2,7),true,(35559/250000)⟩⟩, .regular ⟨.polynomial 3,[131, 2, 127, 5, 75],⟨areaIndex (2,4,9),true,(60013/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(60013/500000)⟩, ⟨areaIndex (0,2,7),true,(35559/250000)⟩, ⟨areaIndex (3,5,9),true,(191261/500000)⟩,
   ⟨areaIndex (2,5,9),true,(183717/500000)⟩, ⟨areaIndex (2,4,8),true,(336879/1000000)⟩, ⟨areaIndex (2,3,8),true,(359511/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(702237/1000000)⟩, ⟨areaIndex (2,3,5),true,(702237/1000000)⟩, ⟨areaIndex (2,5,8),true,(156903/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(302451/500000)⟩, ⟨areaIndex (0,2,8),true,(166089/500000)⟩, ⟨areaIndex (2,5,7),true,(8127/62500)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 4,[6, 122, 126, 8, 9],⟨areaIndex (2,5,7),true,(132087/1000000)⟩⟩, .regular ⟨.polynomial 32,[7, 117, 1, 120, 19],⟨areaIndex (2,3,4),true,(12087/100000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 113, 5, 114, 20],⟨areaIndex (2,5,8),true,(157239/1000000)⟩⟩, .regular ⟨.polynomial 9,[152, 0, 120, 80, 149, 10, 101],⟨areaIndex (0,3,8),true,(124843/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 8, 7, 121, 132, 116, 80],⟨areaIndex (4,8,9),true,(189287/1000000)⟩⟩, .regular ⟨.polynomial 29,[12, 147, 26, 126, 82, 18, 111],⟨areaIndex (5,7,9),true,(29127/200000)⟩⟩,
   .regular ⟨.polynomial 30,[7, 148, 127],⟨areaIndex (0,2,9),true,(82059/250000)⟩⟩, .regular ⟨.polynomial 13,[3, 150, 122],⟨areaIndex (0,3,5),true,(310843/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 129, 2],⟨areaIndex (2,5,9),true,(185361/500000)⟩⟩, .regular ⟨.polynomial 31,[121, 4, 120],⟨areaIndex (4,5,9),true,(375287/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[1],⟨areaIndex (4,5,9),false,(314639/500000)⟩⟩, .regular ⟨.polynomial 33,[9],⟨areaIndex (2,4,5),false,(87913/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(87913/100000)⟩, ⟨areaIndex (4,5,9),false,(314639/500000)⟩, ⟨areaIndex (4,5,9),true,(375287/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(185361/500000)⟩, ⟨areaIndex (0,3,5),true,(310843/1000000)⟩, ⟨areaIndex (0,2,9),true,(82059/250000)⟩,
   ⟨areaIndex (5,7,9),true,(29127/200000)⟩, ⟨areaIndex (4,8,9),true,(189287/1000000)⟩, ⟨areaIndex (0,3,8),true,(124843/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(157239/1000000)⟩, ⟨areaIndex (2,3,4),true,(12087/100000)⟩, ⟨areaIndex (2,5,7),true,(132087/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[117, 133, 154, 13, 8, 17, 24],⟨areaIndex (3,7,8),true,(35759/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[118, 134, 155, 14, 160, 19, 3],⟨areaIndex (4,5,7),true,(368399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[119, 135, 156, 15, 160, 18, 9],⟨areaIndex (4,7,8),true,(154293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[120, 136, 157, 16, 158, 12, 126],⟨areaIndex (5,7,8),true,(51533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[4, 2, 15, 142, 144, 132, 18],⟨areaIndex (3,7,9),true,(123627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[5, 129, 14, 21, 145, 133, 19],⟨areaIndex (3,8,9),true,(203943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[27, 3, 140, 144, 24, 15],⟨areaIndex (2,5,7),true,(132139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[8, 130, 14, 131, 171, 96, 12],⟨areaIndex (0,2,8),true,(332677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[9, 131, 15, 132, 8, 20],⟨areaIndex (2,4,8),false,(300771/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[10, 132, 16, 133, 27, 12],⟨areaIndex (2,5,8),true,(15857/100000)⟩⟩,
   .regular ⟨.polynomial 20,[144, 6],⟨areaIndex (2,3,5),true,(175729/250000)⟩⟩, .regular ⟨.polynomial 21,[145, 7],⟨areaIndex (2,4,5),true,(175729/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(175729/250000)⟩, ⟨areaIndex (2,3,5),true,(175729/250000)⟩, ⟨areaIndex (2,5,8),true,(15857/100000)⟩,
   ⟨areaIndex (2,4,8),false,(300771/500000)⟩, ⟨areaIndex (0,2,8),true,(332677/1000000)⟩, ⟨areaIndex (2,5,7),true,(132139/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(203943/1000000)⟩, ⟨areaIndex (3,7,9),true,(123627/1000000)⟩, ⟨areaIndex (5,7,8),true,(51533/500000)⟩,
   ⟨areaIndex (4,7,8),true,(154293/1000000)⟩, ⟨areaIndex (4,5,7),true,(368399/1000000)⟩, ⟨areaIndex (3,7,8),true,(35759/200000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 22,[154, 146, 11],⟨areaIndex (2,3,8),true,(72959/200000)⟩⟩, .regular ⟨.polynomial 23,[151, 147, 10],⟨areaIndex (2,4,8),true,(340293/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[7, 147, 20],⟨areaIndex (2,5,9),true,(185387/500000)⟩⟩, .regular ⟨.polynomial 25,[142, 9, 138],⟨areaIndex (3,5,9),true,(389943/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[180, 150, 8, 154, 7],⟨areaIndex (0,2,7),true,(143107/1000000)⟩⟩, .regular ⟨.polynomial 3,[27, 2, 157, 5, 105],⟨areaIndex (2,4,9),true,(30371/250000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 152, 156, 8, 9],⟨areaIndex (2,5,7),true,(33297/250000)⟩⟩, .regular ⟨.polynomial 32,[7, 147, 1, 150, 20],⟨areaIndex (2,3,4),true,(30459/250000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 143, 5, 144, 21],⟨areaIndex (2,5,8),true,(79339/500000)⟩⟩, .regular ⟨.polynomial 9,[182, 0, 150, 110, 179, 10, 21],⟨areaIndex (0,3,8),true,(125441/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 8, 7, 151, 162, 146, 110],⟨areaIndex (4,8,9),true,(96927/500000)⟩⟩, .regular ⟨.polynomial 29,[12, 177, 27, 156, 112, 18, 141],⟨areaIndex (5,7,9),true,(146247/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(146247/1000000)⟩, ⟨areaIndex (4,8,9),true,(96927/500000)⟩, ⟨areaIndex (0,3,8),true,(125441/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(79339/500000)⟩, ⟨areaIndex (2,3,4),true,(30459/250000)⟩, ⟨areaIndex (2,5,7),true,(33297/250000)⟩,
   ⟨areaIndex (2,4,9),true,(30371/250000)⟩, ⟨areaIndex (0,2,7),true,(143107/1000000)⟩, ⟨areaIndex (3,5,9),true,(389943/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(185387/500000)⟩, ⟨areaIndex (2,4,8),true,(340293/1000000)⟩, ⟨areaIndex (2,3,8),true,(72959/200000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 30,[7, 178, 157],⟨areaIndex (0,2,9),true,(329107/1000000)⟩⟩, .regular ⟨.polynomial 13,[3, 180, 152],⟨areaIndex (0,3,5),true,(311441/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 159, 2],⟨areaIndex (2,5,9),true,(74487/200000)⟩⟩, .regular ⟨.polynomial 31,[151, 4, 150],⟨areaIndex (4,5,9),true,(189927/500000)⟩⟩,
   .regular ⟨.polynomial 17,[1],⟨areaIndex (4,5,9),false,(125513/200000)⟩⟩, .regular ⟨.polynomial 33,[9],⟨areaIndex (2,4,5),false,(219541/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[147, 163, 184, 13, 8, 17, 24],⟨areaIndex (3,7,8),true,(90939/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[148, 164, 185, 14, 190, 19, 3],⟨areaIndex (4,5,7),true,(92437/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[149, 165, 186, 15, 190, 18, 9],⟨areaIndex (4,7,8),true,(156071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[150, 166, 187, 16, 188, 12, 156],⟨areaIndex (5,7,8),true,(25823/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[4, 2, 15, 172, 174, 162, 18],⟨areaIndex (3,7,9),true,(124447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[5, 159, 14, 21, 175, 163, 19],⟨areaIndex (3,8,9),true,(104033/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(104033/500000)⟩, ⟨areaIndex (3,7,9),true,(124447/1000000)⟩, ⟨areaIndex (5,7,8),true,(25823/250000)⟩,
   ⟨areaIndex (4,7,8),true,(156071/1000000)⟩, ⟨areaIndex (4,5,7),true,(92437/250000)⟩, ⟨areaIndex (3,7,8),true,(90939/500000)⟩,
   ⟨areaIndex (2,4,5),false,(219541/250000)⟩, ⟨areaIndex (4,5,9),false,(125513/200000)⟩, ⟨areaIndex (4,5,9),true,(189927/500000)⟩,
   ⟨areaIndex (2,5,9),true,(74487/200000)⟩, ⟨areaIndex (0,3,5),true,(311441/1000000)⟩, ⟨areaIndex (0,2,9),true,(329107/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[27, 3, 170, 174, 24, 15],⟨areaIndex (2,5,7),true,(33301/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[8, 160, 14, 161, 201, 126, 12],⟨areaIndex (0,2,8),true,(332953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[9, 161, 15, 162, 8, 20],⟨areaIndex (2,4,8),false,(37493/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[10, 162, 16, 163, 27, 12],⟨areaIndex (2,5,8),true,(79679/500000)⟩⟩,
   .regular ⟨.polynomial 20,[174, 6],⟨areaIndex (2,3,5),true,(351571/500000)⟩⟩, .regular ⟨.polynomial 21,[175, 7],⟨areaIndex (2,4,5),true,(351571/500000)⟩⟩,
   .regular ⟨.polynomial 22,[184, 176, 11],⟨areaIndex (2,3,8),true,(183939/500000)⟩⟩, .regular ⟨.polynomial 23,[181, 177, 10],⟨areaIndex (2,4,8),true,(342071/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[7, 177, 20],⟨areaIndex (2,5,9),true,(372451/1000000)⟩⟩, .regular ⟨.polynomial 25,[172, 9, 168],⟨areaIndex (3,5,9),true,(197033/500000)⟩⟩,
   .regular ⟨.polynomial 26,[210, 180, 8, 184, 7],⟨areaIndex (0,2,7),true,(28709/200000)⟩⟩, .regular ⟨.polynomial 3,[27, 2, 187, 5, 135],⟨areaIndex (2,4,9),true,(7633/62500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(7633/62500)⟩, ⟨areaIndex (0,2,7),true,(28709/200000)⟩, ⟨areaIndex (3,5,9),true,(197033/500000)⟩,
   ⟨areaIndex (2,5,9),true,(372451/1000000)⟩, ⟨areaIndex (2,4,8),true,(342071/1000000)⟩, ⟨areaIndex (2,3,8),true,(183939/500000)⟩,
   ⟨areaIndex (2,4,5),true,(351571/500000)⟩, ⟨areaIndex (2,3,5),true,(351571/500000)⟩, ⟨areaIndex (2,5,8),true,(79679/500000)⟩,
   ⟨areaIndex (2,4,8),false,(37493/62500)⟩, ⟨areaIndex (0,2,8),true,(332953/1000000)⟩, ⟨areaIndex (2,5,7),true,(33301/250000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 4,[6, 182, 186, 8, 9],⟨areaIndex (2,5,7),true,(8357/62500)⟩⟩, .regular ⟨.polynomial 32,[7, 177, 1, 180, 20],⟨areaIndex (2,3,4),true,(61149/500000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 173, 5, 174, 21],⟨areaIndex (2,5,8),true,(79697/500000)⟩⟩, .regular ⟨.polynomial 9,[212, 0, 180, 140, 209, 10, 21],⟨areaIndex (0,3,8),true,(1257/10000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 8, 7, 181, 192, 176, 140],⟨areaIndex (4,8,9),true,(39269/200000)⟩⟩, .regular ⟨.polynomial 29,[12, 207, 27, 186, 142, 18, 171],⟨areaIndex (5,7,9),true,(73297/500000)⟩⟩,
   .regular ⟨.polynomial 30,[7, 208, 187],⟨areaIndex (0,2,9),true,(65909/200000)⟩⟩, .regular ⟨.polynomial 13,[3, 210, 182],⟨areaIndex (0,3,5),true,(3117/10000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 189, 2],⟨areaIndex (2,5,9),true,(186653/500000)⟩⟩, .regular ⟨.polynomial 31,[181, 4, 180],⟨areaIndex (4,5,9),true,(76469/200000)⟩⟩,
   .regular ⟨.polynomial 17,[1],⟨areaIndex (4,5,9),false,(313347/500000)⟩⟩, .regular ⟨.polynomial 33,[9],⟨areaIndex (2,4,5),false,(438851/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(438851/500000)⟩, ⟨areaIndex (4,5,9),false,(313347/500000)⟩, ⟨areaIndex (4,5,9),true,(76469/200000)⟩,
   ⟨areaIndex (2,5,9),true,(186653/500000)⟩, ⟨areaIndex (0,3,5),true,(3117/10000)⟩, ⟨areaIndex (0,2,9),true,(65909/200000)⟩,
   ⟨areaIndex (5,7,9),true,(73297/500000)⟩, ⟨areaIndex (4,8,9),true,(39269/200000)⟩, ⟨areaIndex (0,3,8),true,(1257/10000)⟩,
   ⟨areaIndex (2,5,8),true,(79697/500000)⟩, ⟨areaIndex (2,3,4),true,(61149/500000)⟩, ⟨areaIndex (2,5,7),true,(8357/62500)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[177, 193, 214, 13, 8, 17, 24],⟨areaIndex (3,7,8),true,(45893/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[178, 194, 215, 14, 220, 19, 3],⟨areaIndex (4,5,7),true,(370461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[179, 195, 216, 15, 220, 18, 9],⟨areaIndex (4,7,8),true,(78513/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[180, 196, 217, 16, 218, 12, 186],⟨areaIndex (5,7,8),true,(25851/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[4, 2, 15, 202, 204, 192, 18],⟨areaIndex (3,7,9),true,(1249/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[5, 189, 14, 21, 205, 193, 19],⟨areaIndex (3,8,9),true,(42067/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[27, 3, 200, 204, 24, 15],⟨areaIndex (2,5,7),true,(66859/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[8, 190, 14, 191, 231, 156, 12],⟨areaIndex (0,2,8),true,(333093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[9, 191, 15, 192, 8, 20],⟨areaIndex (2,4,8),false,(599081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[10, 192, 16, 193, 27, 12],⟨areaIndex (2,5,8),true,(79871/500000)⟩⟩,
   .regular ⟨.polynomial 20,[204, 6],⟨areaIndex (2,3,5),true,(351627/500000)⟩⟩, .regular ⟨.polynomial 21,[205, 7],⟨areaIndex (2,4,5),true,(351627/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(351627/500000)⟩, ⟨areaIndex (2,3,5),true,(351627/500000)⟩, ⟨areaIndex (2,5,8),true,(79871/500000)⟩,
   ⟨areaIndex (2,4,8),false,(599081/1000000)⟩, ⟨areaIndex (0,2,8),true,(333093/1000000)⟩, ⟨areaIndex (2,5,7),true,(66859/500000)⟩,
   ⟨areaIndex (3,8,9),true,(42067/200000)⟩, ⟨areaIndex (3,7,9),true,(1249/10000)⟩, ⟨areaIndex (5,7,8),true,(25851/250000)⟩,
   ⟨areaIndex (4,7,8),true,(78513/500000)⟩, ⟨areaIndex (4,5,7),true,(370461/1000000)⟩, ⟨areaIndex (3,7,8),true,(45893/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 23,[210, 206, 9],⟨areaIndex (2,4,8),true,(171513/500000)⟩⟩, .regular ⟨.polynomial 24,[6, 206, 19],⟨areaIndex (2,5,9),true,(5833/15625)⟩⟩,
   .regular ⟨.polynomial 25,[201, 8, 197],⟨areaIndex (3,5,9),true,(79267/200000)⟩⟩, .regular ⟨.polynomial 26,[239, 209, 7, 213, 6],⟨areaIndex (0,2,7),true,(1797/12500)⟩⟩,
   .regular ⟨.polynomial 34,[26, 9, 5, 214, 16],⟨areaIndex (2,3,7),true,(93147/1000000)⟩⟩, .regular ⟨.polynomial 3,[27, 3, 217, 5, 165],⟨areaIndex (2,4,9),true,(24489/200000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 212, 216, 8, 9],⟨areaIndex (2,5,7),true,(133969/1000000)⟩⟩, .regular ⟨.polynomial 32,[7, 207, 1, 210, 20],⟨areaIndex (2,3,4),true,(122531/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 203, 6, 204, 21],⟨areaIndex (2,5,8),true,(1997/12500)⟩⟩, .regular ⟨.polynomial 9,[242, 0, 210, 170, 239, 10, 21],⟨areaIndex (0,3,8),true,(31457/250000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 9, 8, 211, 222, 206, 170],⟨areaIndex (4,8,9),true,(98853/500000)⟩⟩, .regular ⟨.polynomial 29,[12, 237, 27, 216, 172, 18, 201],⟨areaIndex (5,7,9),true,(18347/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(18347/125000)⟩, ⟨areaIndex (4,8,9),true,(98853/500000)⟩, ⟨areaIndex (0,3,8),true,(31457/250000)⟩,
   ⟨areaIndex (2,5,8),true,(1997/12500)⟩, ⟨areaIndex (2,3,4),true,(122531/1000000)⟩, ⟨areaIndex (2,5,7),true,(133969/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(24489/200000)⟩, ⟨areaIndex (2,3,7),true,(93147/1000000)⟩, ⟨areaIndex (0,2,7),true,(1797/12500)⟩,
   ⟨areaIndex (3,5,9),true,(79267/200000)⟩, ⟨areaIndex (2,5,9),true,(5833/15625)⟩, ⟨areaIndex (2,4,8),true,(171513/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 30,[8, 238, 217],⟨areaIndex (0,2,9),true,(2061/6250)⟩⟩, .regular ⟨.polynomial 13,[3, 240, 212],⟨areaIndex (0,3,5),true,(77957/250000)⟩⟩,
   .regular ⟨.polynomial 35,[9, 220, 25],⟨areaIndex (2,3,8),true,(369719/1000000)⟩⟩, .regular ⟨.polynomial 15,[8, 220, 3],⟨areaIndex (2,5,9),true,(74749/200000)⟩⟩,
   .regular ⟨.polynomial 31,[212, 5, 211],⟨areaIndex (4,5,9),true,(191853/500000)⟩⟩, .regular ⟨.polynomial 17,[1],⟨areaIndex (4,5,9),false,(125251/200000)⟩⟩,
   .regular ⟨.polynomial 33,[10],⟨areaIndex (2,4,5),false,(877469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[208, 224, 245, 15, 9, 4, 25],⟨areaIndex (3,7,8),true,(184517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[209, 225, 246, 16, 251, 20, 3],⟨areaIndex (4,5,7),true,(74169/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[210, 226, 247, 17, 251, 20, 10],⟨areaIndex (4,7,8),true,(157543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[211, 227, 248, 18, 249, 13, 217],⟨areaIndex (5,7,8),true,(103461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[4, 2, 16, 233, 235, 223, 20],⟨areaIndex (3,7,9),true,(125149/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(125149/1000000)⟩, ⟨areaIndex (5,7,8),true,(103461/1000000)⟩, ⟨areaIndex (4,7,8),true,(157543/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(74169/200000)⟩, ⟨areaIndex (3,7,8),true,(184517/1000000)⟩, ⟨areaIndex (2,4,5),false,(877469/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(125251/200000)⟩, ⟨areaIndex (4,5,9),true,(191853/500000)⟩, ⟨areaIndex (2,5,9),true,(74749/200000)⟩,
   ⟨areaIndex (2,3,8),true,(369719/1000000)⟩, ⟨areaIndex (0,3,5),true,(77957/250000)⟩, ⟨areaIndex (0,2,9),true,(2061/6250)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[5, 220, 15, 23, 236, 224, 21],⟨areaIndex (3,8,9),true,(211581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[28, 3, 231, 235, 25, 16],⟨areaIndex (2,5,7),true,(33493/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[8, 221, 15, 222, 262, 187, 13],⟨areaIndex (0,2,8),true,(333163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[9, 222, 16, 223, 8, 21],⟨areaIndex (2,4,8),false,(23947/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[10, 223, 17, 224, 28, 12],⟨areaIndex (2,5,8),true,(2499/15625)⟩⟩, .regular ⟨.polynomial 20,[235, 6],⟨areaIndex (2,3,5),true,(703311/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[236, 7],⟨areaIndex (2,4,5),true,(703311/1000000)⟩⟩, .regular ⟨.polynomial 23,[241, 237, 9],⟨areaIndex (2,4,8),true,(343543/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 237, 20],⟨areaIndex (2,5,9),true,(93437/250000)⟩⟩, .regular ⟨.polynomial 25,[232, 8, 228],⟨areaIndex (3,5,9),true,(397581/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[270, 240, 7, 244, 6],⟨areaIndex (0,2,7),true,(35967/250000)⟩⟩, .regular ⟨.polynomial 34,[27, 9, 5, 245, 16],⟨areaIndex (2,3,7),true,(93249/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(93249/1000000)⟩, ⟨areaIndex (0,2,7),true,(35967/250000)⟩, ⟨areaIndex (3,5,9),true,(397581/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(93437/250000)⟩, ⟨areaIndex (2,4,8),true,(343543/1000000)⟩, ⟨areaIndex (2,4,5),true,(703311/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(703311/1000000)⟩, ⟨areaIndex (2,5,8),true,(2499/15625)⟩, ⟨areaIndex (2,4,8),false,(23947/40000)⟩,
   ⟨areaIndex (0,2,8),true,(333163/1000000)⟩, ⟨areaIndex (2,5,7),true,(33493/250000)⟩, ⟨areaIndex (3,8,9),true,(211581/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 3,[28, 3, 248, 5, 196],⟨areaIndex (2,4,9),true,(24521/200000)⟩⟩, .regular ⟨.polynomial 4,[6, 243, 247, 8, 9],⟨areaIndex (2,5,7),true,(134099/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 238, 1, 241, 20],⟨areaIndex (2,3,4),true,(2453/20000)⟩⟩, .regular ⟨.polynomial 27,[8, 234, 6, 235, 21],⟨areaIndex (2,5,8),true,(31989/200000)⟩⟩,
   .regular ⟨.polynomial 9,[273, 0, 241, 201, 270, 10, 21],⟨areaIndex (0,3,8),true,(125893/1000000)⟩⟩, .regular ⟨.polynomial 28,[7, 9, 8, 242, 253, 237, 201],⟨areaIndex (4,8,9),true,(198449/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 268, 28, 247, 203, 18, 232],⟨areaIndex (5,7,9),true,(47/320)⟩⟩, .regular ⟨.polynomial 30,[8, 269, 248],⟨areaIndex (0,2,9),true,(82467/250000)⟩⟩,
   .regular ⟨.polynomial 13,[3, 271, 243],⟨areaIndex (0,3,5),true,(311893/1000000)⟩⟩, .regular ⟨.polynomial 35,[9, 251, 25],⟨areaIndex (2,3,8),true,(185383/500000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 251, 3],⟨areaIndex (2,5,9),true,(186987/500000)⟩⟩, .regular ⟨.polynomial 31,[243, 5, 242],⟨areaIndex (4,5,9),true,(384449/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(384449/1000000)⟩, ⟨areaIndex (2,5,9),true,(186987/500000)⟩, ⟨areaIndex (2,3,8),true,(185383/500000)⟩,
   ⟨areaIndex (0,3,5),true,(311893/1000000)⟩, ⟨areaIndex (0,2,9),true,(82467/250000)⟩, ⟨areaIndex (5,7,9),true,(47/320)⟩,
   ⟨areaIndex (4,8,9),true,(198449/1000000)⟩, ⟨areaIndex (0,3,8),true,(125893/1000000)⟩, ⟨areaIndex (2,5,8),true,(31989/200000)⟩,
   ⟨areaIndex (2,3,4),true,(2453/20000)⟩, ⟨areaIndex (2,5,7),true,(134099/1000000)⟩, ⟨areaIndex (2,4,9),true,(24521/200000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 36,[17],⟨areaIndex (2,4,9),false,(296689/1000000)⟩⟩, .regular ⟨.polynomial 17,[1],⟨areaIndex (2,5,9),false,(615551/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[3],⟨areaIndex (4,5,9),false,(313013/500000)⟩⟩, .regular ⟨.polynomial 33,[12],⟨areaIndex (2,4,5),false,(17547/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[241, 257, 278, 17, 11, 6, 27],⟨areaIndex (3,7,8),true,(185037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[242, 258, 279, 18, 284, 22, 5],⟨areaIndex (4,5,7),true,(185527/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[243, 259, 280, 19, 284, 22, 12],⟨areaIndex (4,7,8),true,(157823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[244, 260, 281, 20, 282, 15, 250],⟨areaIndex (5,7,8),true,(10349/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[4, 2, 18, 266, 268, 256, 22],⟨areaIndex (3,7,9),true,(25057/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[5, 253, 17, 25, 269, 257, 23],⟨areaIndex (3,8,9),true,(26533/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[30, 3, 264, 268, 27, 18],⟨areaIndex (2,5,7),true,(1341/10000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[8, 254, 17, 255, 295, 220, 15],⟨areaIndex (0,2,8),true,(333199/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(333199/1000000)⟩, ⟨areaIndex (2,5,7),true,(1341/10000)⟩, ⟨areaIndex (3,8,9),true,(26533/125000)⟩,
   ⟨areaIndex (3,7,9),true,(25057/200000)⟩, ⟨areaIndex (5,7,8),true,(10349/100000)⟩, ⟨areaIndex (4,7,8),true,(157823/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(185527/500000)⟩, ⟨areaIndex (3,7,8),true,(185037/1000000)⟩, ⟨areaIndex (2,4,5),false,(17547/20000)⟩,
   ⟨areaIndex (4,5,9),false,(313013/500000)⟩, ⟨areaIndex (2,5,9),false,(615551/1000000)⟩, ⟨areaIndex (2,4,9),false,(296689/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[9, 255, 18, 256, 8, 23],⟨areaIndex (2,4,8),false,(119693/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[10, 256, 19, 257, 30, 14],⟨areaIndex (2,5,8),true,(160037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[11, 257, 20, 258, 13, 12],⟨areaIndex (2,8,9),false,(476739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[12, 258, 21, 259, 12],⟨areaIndex (4,8,9),false,(220013/500000)⟩⟩,
   .regular ⟨.polynomial 20,[270, 8],⟨areaIndex (2,3,5),true,(35167/50000)⟩⟩, .regular ⟨.polynomial 21,[271, 9],⟨areaIndex (2,4,5),true,(35167/50000)⟩⟩,
   .regular ⟨.polynomial 23,[276, 272, 11],⟨areaIndex (2,4,8),true,(343823/1000000)⟩⟩, .regular ⟨.polynomial 24,[8, 272, 24],⟨areaIndex (2,5,9),true,(14959/40000)⟩⟩,
   .regular ⟨.polynomial 25,[267, 10, 263],⟨areaIndex (3,5,9),true,(49783/125000)⟩⟩, .regular ⟨.polynomial 26,[305, 275, 9, 279, 8],⟨areaIndex (0,2,7),true,(35981/250000)⟩⟩,
   .regular ⟨.polynomial 34,[31, 11, 5, 280, 18],⟨areaIndex (2,3,7),true,(93301/1000000)⟩⟩, .regular ⟨.polynomial 3,[32, 3, 283, 5, 231],⟨areaIndex (2,4,9),true,(1917/15625)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(1917/15625)⟩, ⟨areaIndex (2,3,7),true,(93301/1000000)⟩, ⟨areaIndex (0,2,7),true,(35981/250000)⟩,
   ⟨areaIndex (3,5,9),true,(49783/125000)⟩, ⟨areaIndex (2,5,9),true,(14959/40000)⟩, ⟨areaIndex (2,4,8),true,(343823/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(35167/50000)⟩, ⟨areaIndex (2,3,5),true,(35167/50000)⟩, ⟨areaIndex (4,8,9),false,(220013/500000)⟩,
   ⟨areaIndex (2,8,9),false,(476739/1000000)⟩, ⟨areaIndex (2,5,8),true,(160037/1000000)⟩, ⟨areaIndex (2,4,8),false,(119693/200000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 4,[6, 278, 282, 10, 11],⟨areaIndex (2,5,7),true,(67083/500000)⟩⟩, .regular ⟨.polynomial 32,[7, 273, 1, 276, 22],⟨areaIndex (2,3,4),true,(122711/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 269, 6, 270, 23],⟨areaIndex (2,5,8),true,(160041/1000000)⟩⟩, .regular ⟨.polynomial 9,[308, 0, 276, 236, 305, 10, 23],⟨areaIndex (0,3,8),true,(62963/500000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 9, 8, 277, 288, 272, 236],⟨areaIndex (4,8,9),true,(99427/500000)⟩⟩, .regular ⟨.polynomial 29,[12, 303, 32, 282, 238, 20, 267],⟨areaIndex (5,7,9),true,(9183/62500)⟩⟩,
   .regular ⟨.polynomial 37,[4, 0, 281, 283, 12, 21, 238],⟨areaIndex (4,7,9),true,(126567/1000000)⟩⟩, .regular ⟨.polynomial 30,[9, 305, 284],⟨areaIndex (0,2,9),true,(82481/250000)⟩⟩,
   .regular ⟨.polynomial 13,[4, 307, 279],⟨areaIndex (0,3,5),true,(155963/500000)⟩⟩, .regular ⟨.polynomial 38,[241, 6, 280],⟨areaIndex (2,3,8),false,(653959/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[11, 288, 29],⟨areaIndex (2,3,8),true,(185669/500000)⟩⟩, .regular ⟨.polynomial 15,[10, 288, 5],⟨areaIndex (2,5,9),true,(187047/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(187047/500000)⟩, ⟨areaIndex (2,3,8),true,(185669/500000)⟩, ⟨areaIndex (2,3,8),false,(653959/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(155963/500000)⟩, ⟨areaIndex (0,2,9),true,(82481/250000)⟩, ⟨areaIndex (4,7,9),true,(126567/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(9183/62500)⟩, ⟨areaIndex (4,8,9),true,(99427/500000)⟩, ⟨areaIndex (0,3,8),true,(62963/500000)⟩,
   ⟨areaIndex (2,5,8),true,(160041/1000000)⟩, ⟨areaIndex (2,3,4),true,(122711/1000000)⟩, ⟨areaIndex (2,5,7),true,(67083/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 31,[280, 7, 279],⟨areaIndex (4,5,9),true,(192427/500000)⟩⟩, .regular ⟨.polynomial 36,[19],⟨areaIndex (2,4,9),false,(14833/50000)⟩⟩,
   .regular ⟨.polynomial 17,[1],⟨areaIndex (2,5,9),false,(307573/500000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (4,5,9),false,(312953/500000)⟩⟩,
   .regular ⟨.polynomial 33,[14],⟨areaIndex (2,4,5),false,(877289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[278, 294, 315, 19, 13, 6, 31],⟨areaIndex (3,7,8),true,(185321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[279, 295, 316, 20, 321, 24, 5],⟨areaIndex (4,5,7),true,(185583/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[280, 296, 317, 21, 321, 24, 14],⟨areaIndex (4,7,8),true,(6319/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[281, 297, 318, 22, 319, 17, 287],⟨areaIndex (5,7,8),true,(20701/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[280, 292, 320, 17, 319, 36, 15],⟨areaIndex (7,8,9),true,(52933/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[12, 4, 300, 23, 255, 13, 321],⟨areaIndex (0,5,7),true,(88421/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[6, 4, 22, 305, 307, 295, 26],⟨areaIndex (3,7,9),true,(1567/12500)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(1567/12500)⟩, ⟨areaIndex (0,5,7),true,(88421/500000)⟩, ⟨areaIndex (7,8,9),true,(52933/500000)⟩,
   ⟨areaIndex (5,7,8),true,(20701/200000)⟩, ⟨areaIndex (4,7,8),true,(6319/40000)⟩, ⟨areaIndex (4,5,7),true,(185583/500000)⟩,
   ⟨areaIndex (3,7,8),true,(185321/1000000)⟩, ⟨areaIndex (2,4,5),false,(877289/1000000)⟩, ⟨areaIndex (4,5,9),false,(312953/500000)⟩,
   ⟨areaIndex (2,5,9),false,(307573/500000)⟩, ⟨areaIndex (2,4,9),false,(14833/50000)⟩, ⟨areaIndex (4,5,9),true,(192427/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[7, 292, 21, 29, 308, 296, 27],⟨areaIndex (3,8,9),true,(212637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[36, 5, 303, 307, 31, 22],⟨areaIndex (2,5,7),true,(134167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, false⟩,[35, 4, 303, 304, 12, 34],⟨areaIndex (4,7,9),false,(20147/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[11, 294, 22, 295, 335, 260, 19],⟨areaIndex (0,2,8),true,(333217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[12, 295, 23, 296, 11, 28],⟨areaIndex (2,4,8),false,(598357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[13, 296, 24, 297, 35, 17],⟨areaIndex (2,5,8),true,(16009/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[14, 297, 25, 298, 16, 15],⟨areaIndex (2,8,9),false,(476423/1000000)⟩⟩, .regular ⟨.polynomial 20,[309, 10],⟨areaIndex (2,3,5),true,(140671/200000)⟩⟩,
   .regular ⟨.polynomial 21,[310, 11],⟨areaIndex (2,4,5),true,(140671/200000)⟩⟩, .regular ⟨.polynomial 21,[16, 311],⟨areaIndex (5,7,8),false,(277439/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[316, 312, 14],⟨areaIndex (2,4,8),true,(13759/40000)⟩⟩, .regular ⟨.polynomial 23,[6, 317, 313],⟨areaIndex (4,7,8),false,(412357/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(412357/1000000)⟩, ⟨areaIndex (2,4,8),true,(13759/40000)⟩, ⟨areaIndex (5,7,8),false,(277439/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(140671/200000)⟩, ⟨areaIndex (2,3,5),true,(140671/200000)⟩, ⟨areaIndex (2,8,9),false,(476423/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(16009/100000)⟩, ⟨areaIndex (2,4,8),false,(598357/1000000)⟩, ⟨areaIndex (0,2,8),true,(333217/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(20147/62500)⟩, ⟨areaIndex (2,5,7),true,(134167/1000000)⟩, ⟨areaIndex (3,8,9),true,(212637/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 24,[10, 313, 30],⟨areaIndex (2,5,9),true,(74819/200000)⟩⟩, .regular ⟨.polynomial 39,[315, 314, 15],⟨areaIndex (2,8,9),true,(145933/500000)⟩⟩,
   .regular ⟨.polynomial 25,[309, 13, 305],⟨areaIndex (3,5,9),true,(398637/1000000)⟩⟩, .regular ⟨.polynomial 26,[347, 317, 11, 321, 10],⟨areaIndex (0,2,7),true,(143953/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[38, 14, 8, 322, 23],⟨areaIndex (2,3,7),true,(5833/62500)⟩⟩, .regular ⟨.polynomial 3,[39, 4, 325, 8, 273],⟨areaIndex (2,4,9),true,(122731/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[274, 28, 40, 5, 9],⟨areaIndex (2,3,9),false,(317287/1000000)⟩⟩, .regular ⟨.polynomial 4,[10, 321, 325, 13, 14],⟨areaIndex (2,5,7),true,(134201/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 316, 2, 319, 28],⟨areaIndex (2,3,4),true,(122743/1000000)⟩⟩, .regular ⟨.polynomial 40,[278, 6, 36, 8, 277],⟨areaIndex (0,5,9),true,(125639/500000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 313, 9, 314, 30],⟨areaIndex (2,5,8),true,(40023/250000)⟩⟩, .regular ⟨.polynomial 41,[8, 355, 10, 352, 331, 350, 279],⟨areaIndex (0,4,9),true,(338511/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(338511/1000000)⟩, ⟨areaIndex (2,5,8),true,(40023/250000)⟩, ⟨areaIndex (0,5,9),true,(125639/500000)⟩,
   ⟨areaIndex (2,3,4),true,(122743/1000000)⟩, ⟨areaIndex (2,5,7),true,(134201/1000000)⟩, ⟨areaIndex (2,3,9),false,(317287/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(122731/1000000)⟩, ⟨areaIndex (2,3,7),true,(5833/62500)⟩, ⟨areaIndex (0,2,7),true,(143953/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(398637/1000000)⟩, ⟨areaIndex (2,8,9),true,(145933/500000)⟩, ⟨areaIndex (2,5,9),true,(74819/200000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 6,[16, 346, 9, 8, 332, 25, 33],⟨areaIndex (0,3,7),true,(113179/500000)⟩⟩, .regular ⟨.polynomial 9,[354, 2, 322, 282, 351, 17, 32],⟨areaIndex (0,3,8),true,(125943/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[43, 283, 348, 17, 2, 6, 35],⟨areaIndex (0,4,7),true,(23759/100000)⟩⟩, .regular ⟨.polynomial 28,[12, 16, 14, 324, 335, 319, 283],⟨areaIndex (4,8,9),true,(99537/500000)⟩⟩,
   .regular ⟨.polynomial 29,[20, 350, 43, 329, 285, 28, 314],⟨areaIndex (5,7,9),true,(146957/1000000)⟩⟩, .regular ⟨.polynomial 37,[285, 26, 8, 0, 328, 330, 20],⟨areaIndex (3,7,9),false,(188871/500000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 1, 329, 331, 21, 30, 286],⟨areaIndex (4,7,9),true,(31659/250000)⟩⟩, .regular ⟨.polynomial 43,[15, 6, 14],⟨areaIndex (0,2,3),true,(463639/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 355, 327],⟨areaIndex (0,3,5),true,(311943/1000000)⟩⟩, .regular ⟨.polynomial 44,[352, 348, 16],⟨areaIndex (1,2,3),true,(8729/31250)⟩⟩,
   .regular ⟨.polynomial 38,[290, 11, 329],⟨areaIndex (2,3,8),false,(163477/250000)⟩⟩, .regular ⟨.polynomial 15,[15, 336, 6],⟨areaIndex (2,5,9),true,(187079/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(187079/500000)⟩, ⟨areaIndex (2,3,8),false,(163477/250000)⟩, ⟨areaIndex (1,2,3),true,(8729/31250)⟩,
   ⟨areaIndex (0,3,5),true,(311943/1000000)⟩, ⟨areaIndex (0,2,3),true,(463639/1000000)⟩, ⟨areaIndex (4,7,9),true,(31659/250000)⟩,
   ⟨areaIndex (3,7,9),false,(188871/500000)⟩, ⟨areaIndex (5,7,9),true,(146957/1000000)⟩, ⟨areaIndex (4,8,9),true,(99537/500000)⟩,
   ⟨areaIndex (0,4,7),true,(23759/100000)⟩, ⟨areaIndex (0,3,8),true,(125943/1000000)⟩, ⟨areaIndex (0,3,7),true,(113179/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 31,[328, 8, 327],⟨areaIndex (4,5,9),true,(192537/500000)⟩⟩, .regular ⟨.polynomial 17,[0],⟨areaIndex (2,5,9),false,(307463/500000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (4,5,9),false,(312921/500000)⟩⟩, .regular ⟨.polynomial 33,[18],⟨areaIndex (2,4,5),false,(877257/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[31],⟨areaIndex (2,3,4),false,(59329/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[326, 342, 363, 25, 8, 33, 26],⟨areaIndex (3,5,7),true,(394307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[327, 343, 364, 26, 369, 33, 5],⟨areaIndex (4,5,7),true,(371227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[328, 344, 365, 27, 369, 32, 15],⟨areaIndex (4,7,8),true,(79029/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[329, 345, 366, 28, 367, 21, 335],⟨areaIndex (5,7,8),true,(103513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[328, 340, 368, 19, 367, 45, 16],⟨areaIndex (7,8,9),true,(105881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[6, 3, 26, 352, 25, 38],⟨areaIndex (2,3,7),true,(93341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 4, 27, 353, 355, 343, 32],⟨areaIndex (3,7,9),true,(125401/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(125401/1000000)⟩, ⟨areaIndex (2,3,7),true,(93341/1000000)⟩, ⟨areaIndex (7,8,9),true,(105881/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(103513/1000000)⟩, ⟨areaIndex (4,7,8),true,(79029/500000)⟩, ⟨areaIndex (4,5,7),true,(371227/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(394307/1000000)⟩, ⟨areaIndex (2,3,4),false,(59329/200000)⟩, ⟨areaIndex (2,4,5),false,(877257/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(312921/500000)⟩, ⟨areaIndex (2,5,9),false,(307463/500000)⟩, ⟨areaIndex (4,5,9),true,(192537/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[8, 340, 25, 37, 8],⟨areaIndex (2,5,8),false,(220141/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,3, false⟩,[44, 5, 351, 355, 335, 378, 23],⟨areaIndex (0,3,7),false,(142163/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,8, true⟩,[45, 6, 352, 356, 15, 347],⟨areaIndex (3,7,8),false,(218093/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,5,9, false⟩,[46, 7, 353, 357, 13, 14, 342],⟨areaIndex (5,7,9),false,(349471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,3, true⟩,[45, 6, 353, 354, 17, 360],⟨areaIndex (2,3,7),false,(362783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[14, 344, 25, 345, 13, 35],⟨areaIndex (2,4,8),false,(598299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[15, 345, 26, 346, 45, 18],⟨areaIndex (2,5,8),true,(80059/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[16, 346, 27, 347, 16],⟨areaIndex (4,8,9),false,(219921/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(219921/500000)⟩, ⟨areaIndex (2,5,8),true,(80059/500000)⟩, ⟨areaIndex (2,4,8),false,(598299/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(362783/1000000)⟩, ⟨areaIndex (5,7,9),false,(349471/1000000)⟩, ⟨areaIndex (3,7,8),false,(218093/500000)⟩,
   ⟨areaIndex (0,3,7),false,(142163/250000)⟩, ⟨areaIndex (2,5,8),false,(220141/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(259478966783/500000000000)⟩, ⟨areaIndex (0,1,3),false,(193358237727/250000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),false,(23947/50000)⟩, ⟨areaIndex (0,2,3),true,(463639/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(74184254543/125000000000)⟩, ⟨areaIndex (0,3,4),true,(2987383739/25000000000)⟩, ⟨areaIndex (0,3,4),false,(67081434287/125000000000)⟩,
   ⟨areaIndex (0,3,5),true,(311943/1000000)⟩, ⟨areaIndex (0,3,5),false,(38057/50000)⟩, ⟨areaIndex (0,3,7),true,(113179/500000)⟩,
   ⟨areaIndex (0,3,7),false,(142163/250000)⟩, ⟨areaIndex (0,3,8),true,(125943/1000000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),false,(1677286161/2500000000)⟩, ⟨areaIndex (0,4,7),true,(23759/100000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(338511/1000000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(125639/500000)⟩,
   ⟨areaIndex (0,5,9),false,(38057/50000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(8729/31250)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(308721/500000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(122743/1000000)⟩, ⟨areaIndex (2,3,4),false,(59329/200000)⟩,
   ⟨areaIndex (2,3,5),true,(140671/200000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(93341/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(362783/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(317287/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(140671/200000)⟩, ⟨areaIndex (2,4,5),false,(877257/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(13759/40000)⟩, ⟨areaIndex (2,4,8),false,(598299/1000000)⟩, ⟨areaIndex (2,4,9),true,(122731/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(134201/1000000)⟩, ⟨areaIndex (2,5,8),true,(80059/500000)⟩, ⟨areaIndex (2,5,8),false,(220141/500000)⟩,
   ⟨areaIndex (2,5,9),true,(187079/500000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(145933/500000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(394307/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(398637/1000000)⟩, ⟨areaIndex (3,7,8),false,(218093/500000)⟩, ⟨areaIndex (3,7,9),true,(125401/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(188871/500000)⟩, ⟨areaIndex (4,5,7),true,(371227/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(192537/500000)⟩, ⟨areaIndex (4,5,9),false,(312921/500000)⟩, ⟨areaIndex (4,7,8),false,(412357/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(31659/250000)⟩, ⟨areaIndex (4,8,9),true,(99537/500000)⟩, ⟨areaIndex (4,8,9),false,(219921/500000)⟩,
   ⟨areaIndex (5,7,8),true,(103513/1000000)⟩, ⟨areaIndex (5,7,8),false,(277439/1000000)⟩, ⟨areaIndex (5,7,9),true,(146957/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(349471/1000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(105881/1000000)⟩]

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
  have hsub : exported.all (state27.contains) = true := by decide +kernel
  intro e he
  exact hb28 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmpppmmStage2
