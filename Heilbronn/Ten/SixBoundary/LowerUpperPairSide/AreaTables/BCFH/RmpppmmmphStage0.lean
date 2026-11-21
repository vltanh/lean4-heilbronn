module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpppmmmpH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmmphStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((120281/1000000),(118641/200000)), ((105707/1000000),(525081/1000000)), ((107559/200000),(219709/250000)), ((83193/200000),(887667/1000000)), ((107559/200000),(219709/250000)), ((131769/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((290863/1000000),(45603/62500)), ((213281/1000000),(154569/250000)), ((437631/1000000),(85033/125000)), ((544491/1000000),(907/1000)), ((71/100),(1)), ((120281/1000000),(287917/500000))]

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(142643086699/250000000000)⟩, ⟨areaIndex (2,5,8),false,(43277607283/62500000000)⟩, ⟨areaIndex (2,4,8),false,(88241/200000)⟩,
   ⟨areaIndex (2,4,5),false,(219709/250000)⟩, ⟨areaIndex (2,3,5),false,(187917574853/200000000000)⟩, ⟨areaIndex (2,3,4),false,(92441/200000)⟩,
   ⟨areaIndex (1,5,9),false,(477581342319/500000000000)⟩, ⟨areaIndex (1,4,5),false,(219709/250000)⟩, ⟨areaIndex (1,3,5),false,(988125615569/1000000000000)⟩,
   ⟨areaIndex (1,3,4),false,(17863987877/25000000000)⟩, ⟨areaIndex (1,2,4),false,(773129/1000000)⟩, ⟨areaIndex (0,5,9),false,(879719/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(879719/1000000)⟩, ⟨areaIndex (0,4,5),false,(193282181771/250000000000)⟩, ⟨areaIndex (0,2,8),false,(193304953317/250000000000)⟩,
   ⟨areaIndex (0,2,5),false,(193282181771/250000000000)⟩, ⟨areaIndex (0,2,4),false,(219709/250000)⟩, ⟨areaIndex (0,2,3),false,(106498600779/125000000000)⟩,
   ⟨areaIndex (0,1,4),false,(29397209391/40000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(107356913301/250000000000)⟩, ⟨areaIndex (2,3,4),true,(30291/250000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(107559/200000)⟩, ⟨areaIndex (0,2,3),true,(13964918839/50000000000)⟩,
   ⟨areaIndex (0,1,8),true,(97480660781/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(19709872091/125000000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (142643086699/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (43277607283/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (88241/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (219709/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (187917574853/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (92441/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (477581342319/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (219709/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (988125615569/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (17863987877/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (773129/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (879719/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (879719/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (193282181771/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (193304953317/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (193282181771/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (219709/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (106498600779/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (29397209391/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (107356913301/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (30291/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (107559/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (13964918839/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (97480660781/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (19709872091/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 7 0 2 4 5

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 5 8 2 3 4 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .affine (0,4,5,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (4,5,8,9)

def clause10 : Clause := [(relation10.index facts false).getD []]

def terms11 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms12 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms14 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[(0,1,3),(1,3,4)]), ((-1156/625),[(0,1,3)]), ((1156/625),[(0,1,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 3) (b := 4)
        (c := 5) (d := 0) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms18 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation19 : Relation := .fan (0,1,3) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (0,3,9) 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .fan (0,4,5) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (1,2,8) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (1,3,4) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,5,8) 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (2,5,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 1 7 2 3 4 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 2 5 0 3 4 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 4 8 2 3 5 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 5 7 2 3 4 9

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 7 9 2 3 4 5

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (0,2,3,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,4,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 2 7 3 4 5 9

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (4,5,9) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   clause11_holds S hbox hs,
   clause12_holds S hbox hs,
   clause13_holds S hs,
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[62, 50, 59, 55, 18],⟨areaIndex (0,2,5),true,(103359/1000000)⟩⟩, .regular ⟨.polynomial 1,[63, 35, 0, 47, 17],⟨areaIndex (1,2,5),true,(106253/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[40, 32, 37, 36, 6],⟨areaIndex (2,4,9),true,(10467/100000)⟩⟩, .regular ⟨.polynomial 3,[37, 32, 36, 35, 4],⟨areaIndex (2,4,7),true,(105699/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[59, 26, 53, 38, 17],⟨areaIndex (2,4,8),true,(148173/1000000)⟩⟩, .regular ⟨.polynomial 5,[64, 39, 55, 3, 12],⟨areaIndex (0,2,5),true,(107171/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[59, 28, 55, 37, 8],⟨areaIndex (0,5,8),true,(58809/500000)⟩⟩, .regular ⟨.polynomial 7,[41, 65, 57, 52, 1, 47, 23],⟨areaIndex (1,5,7),true,(22861/200000)⟩⟩,
   .regular ⟨.polynomial 8,[34, 39, 5, 33, 43, 30, 13],⟨areaIndex (5,8,9),true,(9591/100000)⟩⟩, .regular ⟨.polynomial 9,[58, 2, 31],⟨areaIndex (0,4,5),true,(151809/500000)⟩⟩,
   .regular ⟨.polynomial 10,[32, 31, 1],⟨areaIndex (4,5,9),true,(28191/100000)⟩⟩, .regular ⟨.polynomial 11,[45],⟨areaIndex (2,4,9),false,(153/500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (4,5,9),true,(28191/100000)⟩, ⟨areaIndex (0,4,5),true,(151809/500000)⟩,
   ⟨areaIndex (5,8,9),true,(9591/100000)⟩, ⟨areaIndex (1,5,7),true,(22861/200000)⟩, ⟨areaIndex (0,5,8),true,(58809/500000)⟩,
   ⟨areaIndex (0,2,5),true,(107171/1000000)⟩, ⟨areaIndex (2,4,8),true,(148173/1000000)⟩, ⟨areaIndex (2,4,7),true,(105699/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(10467/100000)⟩, ⟨areaIndex (1,2,5),true,(106253/1000000)⟩, ⟨areaIndex (0,2,5),true,(103359/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[42],⟨areaIndex (4,5,9),false,(721/1000)⟩⟩, .support 13 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [36, 13] ⟨areaIndex (3,5,7),true,(123389/1000000)⟩,
   .regular ⟨.polynomial 14,[4],⟨areaIndex (0,2,5),true,(151809/500000)⟩⟩, .regular ⟨.polynomial 15,[43],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 16,[50],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[34, 53, 69, 71, 7, 51, 45],⟨areaIndex (4,5,7),true,(326987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[35, 54, 70, 72, 67, 13, 45],⟨areaIndex (4,7,8),true,(49511/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[36, 55, 71, 73, 12, 50, 44],⟨areaIndex (5,7,8),true,(11599/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[34, 49, 68, 74, 71, 55, 44],⟨areaIndex (3,7,9),true,(115371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[34, 43, 14, 70, 37, 36],⟨areaIndex (0,2,8),false,(152081/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,9, true⟩,[35, 44, 15, 71, 34, 33],⟨areaIndex (0,8,9),false,(386949/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[36, 45, 16, 72, 81, 63, 15],⟨areaIndex (1,7,8),true,(47781/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(47781/500000)⟩, ⟨areaIndex (0,8,9),false,(386949/500000)⟩, ⟨areaIndex (0,2,8),false,(152081/200000)⟩,
   ⟨areaIndex (3,7,9),true,(115371/1000000)⟩, ⟨areaIndex (5,7,8),true,(11599/100000)⟩, ⟨areaIndex (4,7,8),true,(49511/500000)⟩,
   ⟨areaIndex (4,5,7),true,(326987/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (0,2,5),true,(151809/500000)⟩, ⟨areaIndex (3,5,7),true,(123389/1000000)⟩, ⟨areaIndex (4,5,9),false,(721/1000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[37, 46, 17, 73, 9, 27],⟨areaIndex (2,5,8),false,(630883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[2, 44, 72, 73, 87, 69, 68],⟨areaIndex (1,2,7),true,(115351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[36, 22, 66, 0, 83, 79, 75],⟨areaIndex (0,7,8),true,(57993/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[35, 13, 19, 68, 70, 62, 57],⟨areaIndex (2,7,9),true,(22101/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[34, 48, 67, 20, 70, 56, 54],⟨areaIndex (3,4,7),true,(6461/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[13, 15, 61, 65, 91, 90, 88],⟨areaIndex (0,1,7),true,(116991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[33, 52, 61, 25, 15, 20],⟨areaIndex (0,5,8),true,(128517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 11, 60, 63, 65, 26],⟨areaIndex (2,4,7),true,(62073/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[7, 12, 61, 64, 29, 21, 53],⟨areaIndex (4,7,9),true,(122993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[33, 55, 58, 60, 94, 93, 92],⟨areaIndex (0,1,8),true,(133859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[34, 56, 59, 61, 90, 89, 19],⟨areaIndex (0,2,8),true,(65079/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[35, 57, 60, 62, 14, 2, 55],⟨areaIndex (7,8,9),true,(20307/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(20307/200000)⟩, ⟨areaIndex (0,2,8),true,(65079/200000)⟩, ⟨areaIndex (0,1,8),true,(133859/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(122993/1000000)⟩, ⟨areaIndex (2,4,7),true,(62073/500000)⟩, ⟨areaIndex (0,5,8),true,(128517/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(116991/1000000)⟩, ⟨areaIndex (3,4,7),true,(6461/50000)⟩, ⟨areaIndex (2,7,9),true,(22101/200000)⟩,
   ⟨areaIndex (0,7,8),true,(57993/500000)⟩, ⟨areaIndex (1,2,7),true,(115351/1000000)⟩, ⟨areaIndex (2,5,8),false,(630883/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[23, 27, 57, 58, 48, 47],⟨areaIndex (0,8,9),false,(766247/1000000)⟩⟩, .support 17 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [98, 46] ⟨areaIndex (0,1,4),true,(171213/1000000)⟩,
   .regular ⟨.polynomial 18,[67, 19],⟨areaIndex (2,4,5),true,(87359/125000)⟩⟩, .regular ⟨.polynomial 19,[9, 91, 80],⟨areaIndex (0,1,3),true,(302991/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[92, 87, 19],⟨areaIndex (0,3,9),true,(301371/1000000)⟩⟩, .regular ⟨.polynomial 21,[90, 10, 63],⟨areaIndex (0,4,5),true,(314517/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 18, 71],⟨areaIndex (1,2,8),true,(303913/1000000)⟩⟩, .regular ⟨.polynomial 23,[84, 83, 14],⟨areaIndex (1,3,4),true,(15761/50000)⟩⟩,
   .regular ⟨.polynomial 24,[76, 73, 24],⟨areaIndex (2,5,8),true,(30199/100000)⟩⟩, .regular ⟨.polynomial 25,[77, 17, 65],⟨areaIndex (2,5,9),true,(59301/200000)⟩⟩,
   .regular ⟨.polynomial 26,[101, 78, 31, 14, 49],⟨areaIndex (0,2,7),true,(499/5000)⟩⟩, .regular ⟨.polynomial 2,[85, 1, 82, 8, 31],⟨areaIndex (2,4,9),true,(139973/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(139973/1000000)⟩, ⟨areaIndex (0,2,7),true,(499/5000)⟩, ⟨areaIndex (2,5,9),true,(59301/200000)⟩,
   ⟨areaIndex (2,5,8),true,(30199/100000)⟩, ⟨areaIndex (1,3,4),true,(15761/50000)⟩, ⟨areaIndex (1,2,8),true,(303913/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(314517/1000000)⟩, ⟨areaIndex (0,3,9),true,(301371/1000000)⟩, ⟨areaIndex (0,1,3),true,(302991/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(87359/125000)⟩, ⟨areaIndex (0,1,4),true,(171213/1000000)⟩, ⟨areaIndex (0,8,9),false,(766247/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 3,[9, 77, 43, 80, 23],⟨areaIndex (2,4,7),true,(1951/15625)⟩⟩, .regular ⟨.polynomial 27,[86, 75, 84, 77, 32],⟨areaIndex (3,5,9),true,(107653/500000)⟩⟩,
   .regular ⟨.polynomial 28,[105, 78, 8, 88, 53],⟨areaIndex (0,3,4),true,(214093/1000000)⟩⟩, .regular ⟨.polynomial 4,[106, 73, 100, 12, 64],⟨areaIndex (2,4,8),true,(148759/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[13, 78, 4, 80, 39],⟨areaIndex (2,3,4),true,(14431/100000)⟩⟩, .regular ⟨.polynomial 30,[38, 75, 11, 8, 56],⟨areaIndex (0,5,8),true,(28041/200000)⟩⟩,
   .regular ⟨.polynomial 7,[15, 24, 12, 28, 39, 94, 70],⟨areaIndex (1,5,7),true,(33289/200000)⟩⟩, .regular ⟨.polynomial 31,[81, 29, 7, 96, 90, 95, 38],⟨areaIndex (1,7,9),true,(105863/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 88, 27, 41, 108, 17, 40],⟨areaIndex (0,4,7),true,(10761/62500)⟩⟩, .regular ⟨.polynomial 33,[7, 5, 11, 84, 92, 79, 41],⟨areaIndex (4,8,9),true,(94663/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 78, 84, 90, 93, 40, 46],⟨areaIndex (3,5,7),true,(85751/500000)⟩⟩, .regular ⟨.polynomial 8,[85, 14, 11, 84, 94, 81, 42],⟨areaIndex (5,8,9),true,(81293/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(81293/500000)⟩, ⟨areaIndex (3,5,7),true,(85751/500000)⟩, ⟨areaIndex (4,8,9),true,(94663/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(10761/62500)⟩, ⟨areaIndex (1,7,9),true,(105863/1000000)⟩, ⟨areaIndex (1,5,7),true,(33289/200000)⟩,
   ⟨areaIndex (0,5,8),true,(28041/200000)⟩, ⟨areaIndex (2,3,4),true,(14431/100000)⟩, ⟨areaIndex (2,4,8),true,(148759/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(214093/1000000)⟩, ⟨areaIndex (3,5,9),true,(107653/500000)⟩, ⟨areaIndex (2,4,7),true,(1951/15625)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[7, 80, 88, 32, 21, 39, 44],⟨areaIndex (4,7,9),true,(34641/200000)⟩⟩, .regular ⟨.polynomial 36,[14, 113, 97],⟨areaIndex (0,2,3),true,(1429/5000)⟩⟩,
   .regular ⟨.polynomial 9,[111, 8, 84],⟨areaIndex (0,4,5),true,(65241/200000)⟩⟩, .regular ⟨.polynomial 37,[6, 110, 2],⟨areaIndex (0,4,9),true,(438381/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[86, 6, 4],⟨areaIndex (4,5,9),true,(350249/1000000)⟩⟩, .regular ⟨.polynomial 11,[26],⟨areaIndex (2,4,9),false,(37641/125000)⟩⟩,
   .regular ⟨.polynomial 12,[20],⟨areaIndex (4,5,9),false,(140699/200000)⟩⟩, .regular ⟨.polynomial 14,[4],⟨areaIndex (0,2,5),true,(65241/200000)⟩⟩,
   .regular ⟨.polynomial 16,[15],⟨areaIndex (2,4,5),false,(85569/100000)⟩⟩, .regular ⟨.polynomial 16,[30],⟨areaIndex (2,3,4),false,(37641/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[87, 106, 122, 23, 7, 31, 98],⟨areaIndex (4,5,7),true,(5156/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[88, 107, 123, 24, 120, 19, 98],⟨areaIndex (4,7,8),true,(49543/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(49543/500000)⟩, ⟨areaIndex (4,5,7),true,(5156/15625)⟩, ⟨areaIndex (2,3,4),false,(37641/125000)⟩,
   ⟨areaIndex (2,4,5),false,(85569/100000)⟩, ⟨areaIndex (0,2,5),true,(65241/200000)⟩, ⟨areaIndex (4,5,9),false,(140699/200000)⟩,
   ⟨areaIndex (2,4,9),false,(37641/125000)⟩, ⟨areaIndex (4,5,9),true,(350249/1000000)⟩, ⟨areaIndex (0,4,9),true,(438381/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(65241/200000)⟩, ⟨areaIndex (0,2,3),true,(1429/5000)⟩, ⟨areaIndex (4,7,9),true,(34641/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[89, 108, 124, 25, 18, 27, 97],⟨areaIndex (5,7,8),true,(24193/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[89, 24, 16, 26, 32, 108, 99],⟨areaIndex (3,7,9),true,(24521/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[87, 96, 20, 123, 44, 114, 19],⟨areaIndex (1,7,8),true,(1309/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[88, 97, 21, 124, 7, 6],⟨areaIndex (2,5,8),false,(152647/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[89, 98, 22, 125, 35, 102, 26],⟨areaIndex (3,8,9),true,(132777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[90, 99, 23, 126, 13, 12],⟨areaIndex (4,8,9),true,(5929/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[41, 42, 125, 51, 140, 35, 121],⟨areaIndex (1,2,7),true,(59299/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[89, 30, 119, 0, 45, 44, 128],⟨areaIndex (0,7,8),true,(127553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[88, 21, 25, 121, 123, 115, 34],⟨areaIndex (2,7,9),true,(112153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[87, 101, 25, 26, 37, 109, 107],⟨areaIndex (3,4,7),true,(135251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[66, 23, 114, 118, 144, 42, 141],⟨areaIndex (0,1,7),true,(60043/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[14, 105, 38, 31, 15, 20],⟨areaIndex (0,5,8),true,(150577/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(150577/1000000)⟩, ⟨areaIndex (0,1,7),true,(60043/500000)⟩, ⟨areaIndex (3,4,7),true,(135251/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(112153/1000000)⟩, ⟨areaIndex (0,7,8),true,(127553/1000000)⟩, ⟨areaIndex (1,2,7),true,(59299/500000)⟩,
   ⟨areaIndex (4,8,9),true,(5929/62500)⟩, ⟨areaIndex (3,8,9),true,(132777/1000000)⟩, ⟨areaIndex (2,5,8),false,(152647/250000)⟩,
   ⟨areaIndex (1,7,8),true,(1309/12500)⟩, ⟨areaIndex (3,7,9),true,(24521/200000)⟩, ⟨areaIndex (5,7,8),true,(24193/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 11, 113, 116, 45, 32],⟨areaIndex (2,4,7),true,(8069/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[85, 107, 110, 112, 45, 47, 144],⟨areaIndex (0,1,8),true,(5599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[86, 108, 111, 113, 24, 141, 18],⟨areaIndex (0,2,8),true,(333459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[87, 109, 112, 114, 13, 26, 107],⟨areaIndex (7,8,9),true,(55449/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[21, 28, 10, 110, 100, 99],⟨areaIndex (0,8,9),false,(763423/1000000)⟩⟩, .support 17 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [49, 98] ⟨areaIndex (0,1,4),true,(37187/200000)⟩,
   .regular ⟨.polynomial 18,[119, 18],⟨areaIndex (2,4,5),true,(87367/125000)⟩⟩, .regular ⟨.polynomial 19,[8, 143, 132],⟨areaIndex (0,1,3),true,(153043/500000)⟩⟩,
   .regular ⟨.polynomial 20,[144, 139, 18],⟨areaIndex (0,3,9),true,(61721/200000)⟩⟩, .regular ⟨.polynomial 21,[142, 9, 115],⟨areaIndex (0,4,5),true,(336577/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[15, 19, 123],⟨areaIndex (1,2,8),true,(158159/500000)⟩⟩, .regular ⟨.polynomial 23,[136, 135, 13],⟨areaIndex (1,3,4),true,(321251/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(321251/1000000)⟩, ⟨areaIndex (1,2,8),true,(158159/500000)⟩, ⟨areaIndex (0,4,5),true,(336577/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(61721/200000)⟩, ⟨areaIndex (0,1,3),true,(153043/500000)⟩, ⟨areaIndex (2,4,5),true,(87367/125000)⟩,
   ⟨areaIndex (0,1,4),true,(37187/200000)⟩, ⟨areaIndex (0,8,9),false,(763423/1000000)⟩, ⟨areaIndex (7,8,9),true,(55449/500000)⟩,
   ⟨areaIndex (0,2,8),true,(333459/1000000)⟩, ⟨areaIndex (0,1,8),true,(5599/40000)⟩, ⟨areaIndex (2,4,7),true,(8069/62500)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 24,[128, 125, 23],⟨areaIndex (2,5,8),true,(61393/200000)⟩⟩, .regular ⟨.polynomial 25,[129, 16, 117],⟨areaIndex (2,5,9),true,(298153/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[114, 82, 30, 45, 7],⟨areaIndex (0,2,3),false,(209807/250000)⟩⟩, .regular ⟨.polynomial 26,[154, 131, 31, 14, 30],⟨areaIndex (0,2,7),true,(53833/500000)⟩⟩,
   .regular ⟨.polynomial 2,[47, 2, 135, 9, 84],⟨areaIndex (2,4,9),true,(14983/100000)⟩⟩, .regular ⟨.polynomial 3,[10, 130, 49, 133, 25],⟨areaIndex (2,4,7),true,(64557/500000)⟩⟩,
   .regular ⟨.polynomial 27,[139, 128, 137, 130, 32],⟨areaIndex (3,5,9),true,(218789/1000000)⟩⟩, .regular ⟨.polynomial 28,[158, 131, 9, 50, 34],⟨areaIndex (0,3,4),true,(14507/62500)⟩⟩,
   .regular ⟨.polynomial 4,[159, 126, 153, 13, 117],⟨areaIndex (2,4,8),true,(74383/500000)⟩⟩, .regular ⟨.polynomial 29,[14, 131, 4, 133, 38],⟨areaIndex (2,3,4),true,(75909/500000)⟩⟩,
   .regular ⟨.polynomial 30,[38, 128, 12, 9, 37],⟨areaIndex (0,5,8),true,(78097/500000)⟩⟩, .regular ⟨.polynomial 7,[16, 24, 13, 28, 39, 147, 123],⟨areaIndex (1,5,7),true,(43861/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(43861/250000)⟩, ⟨areaIndex (0,5,8),true,(78097/500000)⟩, ⟨areaIndex (2,3,4),true,(75909/500000)⟩,
   ⟨areaIndex (2,4,8),true,(74383/500000)⟩, ⟨areaIndex (0,3,4),true,(14507/62500)⟩, ⟨areaIndex (3,5,9),true,(218789/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(64557/500000)⟩, ⟨areaIndex (2,4,9),true,(14983/100000)⟩, ⟨areaIndex (0,2,7),true,(53833/500000)⟩,
   ⟨areaIndex (0,2,3),false,(209807/250000)⟩, ⟨areaIndex (2,5,9),true,(298153/1000000)⟩, ⟨areaIndex (2,5,8),true,(61393/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 31,[134, 29, 7, 149, 143, 148, 38],⟨areaIndex (1,7,9),true,(55811/500000)⟩⟩, .regular ⟨.polynomial 32,[5, 141, 27, 41, 161, 18, 93],⟨areaIndex (0,4,7),true,(36257/200000)⟩⟩,
   .regular ⟨.polynomial 39,[138, 29, 7, 8, 136, 142, 43],⟨areaIndex (2,3,7),true,(3029/31250)⟩⟩, .regular ⟨.polynomial 33,[8, 6, 13, 138, 146, 133, 95],⟨areaIndex (4,8,9),true,(95597/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 132, 138, 144, 147, 41, 46],⟨areaIndex (3,5,7),true,(177521/1000000)⟩⟩, .regular ⟨.polynomial 8,[139, 16, 12, 138, 148, 135, 43],⟨areaIndex (5,8,9),true,(84899/500000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 134, 142, 33, 23, 40, 98],⟨areaIndex (4,7,9),true,(90917/500000)⟩⟩, .regular ⟨.polynomial 36,[15, 167, 4],⟨areaIndex (0,2,3),true,(148797/500000)⟩⟩,
   .regular ⟨.polynomial 9,[165, 9, 138],⟨areaIndex (0,4,5),true,(171097/500000)⟩⟩, .regular ⟨.polynomial 37,[7, 164, 2],⟨areaIndex (0,4,9),true,(456119/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[140, 6, 4],⟨areaIndex (4,5,9),true,(71679/200000)⟩⟩, .regular ⟨.polynomial 11,[28],⟨areaIndex (2,4,9),false,(37633/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(37633/125000)⟩, ⟨areaIndex (4,5,9),true,(71679/200000)⟩, ⟨areaIndex (0,4,9),true,(456119/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(171097/500000)⟩, ⟨areaIndex (0,2,3),true,(148797/500000)⟩, ⟨areaIndex (4,7,9),true,(90917/500000)⟩,
   ⟨areaIndex (5,8,9),true,(84899/500000)⟩, ⟨areaIndex (3,5,7),true,(177521/1000000)⟩, ⟨areaIndex (4,8,9),true,(95597/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(3029/31250)⟩, ⟨areaIndex (0,4,7),true,(36257/200000)⟩, ⟨areaIndex (1,7,9),true,(55811/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 12,[22],⟨areaIndex (4,5,9),false,(701847/1000000)⟩⟩, .regular ⟨.polynomial 14,[4],⟨areaIndex (0,2,5),true,(171097/500000)⟩⟩,
   .regular ⟨.polynomial 16,[16],⟨areaIndex (2,4,5),false,(424091/500000)⟩⟩, .regular ⟨.polynomial 16,[32],⟨areaIndex (2,3,4),false,(37633/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[25, 13, 176, 24, 7, 33, 152],⟨areaIndex (4,5,7),true,(166417/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[26, 14, 177, 25, 174, 20, 152],⟨areaIndex (4,7,8),true,(99179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[27, 15, 178, 26, 19, 29, 151],⟨areaIndex (5,7,8),true,(124009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[105, 156, 47, 27, 34, 162, 50],⟨areaIndex (3,7,9),true,(125001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[141, 150, 21, 177, 45, 168, 20],⟨areaIndex (1,7,8),true,(4247/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[142, 151, 22, 178, 7, 6],⟨areaIndex (2,5,8),false,(602963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[143, 152, 23, 179, 37, 156, 27],⟨areaIndex (3,8,9),true,(67033/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[144, 153, 24, 180, 13, 12],⟨areaIndex (4,8,9),true,(48989/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(48989/500000)⟩, ⟨areaIndex (3,8,9),true,(67033/500000)⟩, ⟨areaIndex (2,5,8),false,(602963/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(4247/40000)⟩, ⟨areaIndex (3,7,9),true,(125001/1000000)⟩, ⟨areaIndex (5,7,8),true,(124009/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(99179/1000000)⟩, ⟨areaIndex (4,5,7),true,(166417/500000)⟩, ⟨areaIndex (2,3,4),false,(37633/125000)⟩,
   ⟨areaIndex (2,4,5),false,(424091/500000)⟩, ⟨areaIndex (0,2,5),true,(171097/500000)⟩, ⟨areaIndex (4,5,9),false,(701847/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[43, 44, 179, 52, 194, 37, 175],⟨areaIndex (1,2,7),true,(30051/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[143, 31, 173, 0, 47, 46, 182],⟨areaIndex (0,7,8),true,(129769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[142, 21, 26, 175, 177, 169, 36],⟨areaIndex (2,7,9),true,(28077/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[141, 155, 26, 27, 39, 163, 161],⟨areaIndex (3,4,7),true,(428/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[120, 23, 168, 25, 198, 44, 195],⟨areaIndex (0,1,7),true,(24097/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[14, 159, 40, 32, 15, 20],⟨areaIndex (0,5,8),true,(161363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 11, 167, 170, 47, 33],⟨areaIndex (2,4,7),true,(32687/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[139, 161, 164, 166, 47, 49, 198],⟨areaIndex (0,1,8),true,(142879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[140, 162, 165, 167, 24, 195, 18],⟨areaIndex (0,2,8),true,(172007/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[141, 163, 166, 168, 13, 26, 161],⟨areaIndex (7,8,9),true,(22539/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[21, 28, 10, 164, 154, 153],⟨areaIndex (0,8,9),false,(15263/20000)⟩⟩, .support 17 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [51, 152] ⟨areaIndex (0,1,4),true,(37567/200000)⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(37567/200000)⟩, ⟨areaIndex (0,8,9),false,(15263/20000)⟩, ⟨areaIndex (7,8,9),true,(22539/200000)⟩,
   ⟨areaIndex (0,2,8),true,(172007/500000)⟩, ⟨areaIndex (0,1,8),true,(142879/1000000)⟩, ⟨areaIndex (2,4,7),true,(32687/250000)⟩,
   ⟨areaIndex (0,5,8),true,(161363/1000000)⟩, ⟨areaIndex (0,1,7),true,(24097/200000)⟩, ⟨areaIndex (3,4,7),true,(428/3125)⟩,
   ⟨areaIndex (2,7,9),true,(28077/250000)⟩, ⟨areaIndex (0,7,8),true,(129769/1000000)⟩, ⟨areaIndex (1,2,7),true,(30051/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 18,[173, 18],⟨areaIndex (2,4,5),true,(699029/1000000)⟩⟩, .regular ⟨.polynomial 19,[8, 197, 186],⟨areaIndex (0,1,3),true,(61297/200000)⟩⟩,
   .regular ⟨.polynomial 20,[198, 193, 18],⟨areaIndex (0,3,9),true,(311001/1000000)⟩⟩, .regular ⟨.polynomial 21,[196, 9, 169],⟨areaIndex (0,4,5),true,(347363/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[15, 19, 177],⟨areaIndex (1,2,8),true,(319379/1000000)⟩⟩, .regular ⟨.polynomial 23,[190, 189, 13],⟨areaIndex (1,3,4),true,(4037/12500)⟩⟩,
   .regular ⟨.polynomial 24,[182, 179, 23],⟨areaIndex (2,5,8),true,(310009/1000000)⟩⟩, .regular ⟨.polynomial 25,[183, 16, 171],⟨areaIndex (2,5,9),true,(74577/250000)⟩⟩,
   .regular ⟨.polynomial 40,[174, 20, 38],⟨areaIndex (4,5,9),true,(45097/125000)⟩⟩, .regular ⟨.polynomial 38,[169, 137, 31, 47, 8],⟨areaIndex (0,2,3),false,(41607/50000)⟩⟩,
   .regular ⟨.polynomial 26,[209, 186, 32, 15, 31],⟨areaIndex (0,2,7),true,(27929/250000)⟩⟩, .regular ⟨.polynomial 2,[49, 3, 190, 10, 139],⟨areaIndex (2,4,9),true,(152979/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(152979/1000000)⟩, ⟨areaIndex (0,2,7),true,(27929/250000)⟩, ⟨areaIndex (0,2,3),false,(41607/50000)⟩,
   ⟨areaIndex (4,5,9),true,(45097/125000)⟩, ⟨areaIndex (2,5,9),true,(74577/250000)⟩, ⟨areaIndex (2,5,8),true,(310009/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(4037/12500)⟩, ⟨areaIndex (1,2,8),true,(319379/1000000)⟩, ⟨areaIndex (0,4,5),true,(347363/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(311001/1000000)⟩, ⟨areaIndex (0,1,3),true,(61297/200000)⟩, ⟨areaIndex (2,4,5),true,(699029/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 3,[11, 185, 51, 188, 26],⟨areaIndex (2,4,7),true,(65381/500000)⟩⟩, .regular ⟨.polynomial 27,[194, 183, 192, 185, 33],⟨areaIndex (3,5,9),true,(54709/250000)⟩⟩,
   .regular ⟨.polynomial 28,[213, 186, 10, 52, 35],⟨areaIndex (0,3,4),true,(59769/250000)⟩⟩, .regular ⟨.polynomial 4,[214, 181, 208, 14, 172],⟨areaIndex (2,4,8),true,(74389/500000)⟩⟩,
   .regular ⟨.polynomial 41,[209, 7, 42, 182, 173],⟨areaIndex (4,8,9),true,(12283/125000)⟩⟩, .regular ⟨.polynomial 29,[16, 187, 5, 189, 40],⟨areaIndex (2,3,4),true,(153439/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[40, 184, 14, 11, 39],⟨areaIndex (0,5,8),true,(514/3125)⟩⟩, .regular ⟨.polynomial 7,[18, 26, 15, 30, 41, 203, 179],⟨areaIndex (1,5,7),true,(44889/250000)⟩⟩,
   .regular ⟨.polynomial 31,[190, 31, 8, 205, 199, 204, 40],⟨areaIndex (1,7,9),true,(22623/200000)⟩⟩, .regular ⟨.polynomial 32,[6, 197, 29, 43, 217, 20, 149],⟨areaIndex (0,4,7),true,(93003/500000)⟩⟩,
   .regular ⟨.polynomial 39,[194, 31, 8, 9, 192, 198, 45],⟨areaIndex (2,3,7),true,(97739/1000000)⟩⟩, .regular ⟨.polynomial 34,[5, 187, 193, 199, 202, 42, 47],⟨areaIndex (3,5,7),true,(178939/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(178939/1000000)⟩, ⟨areaIndex (2,3,7),true,(97739/1000000)⟩, ⟨areaIndex (0,4,7),true,(93003/500000)⟩,
   ⟨areaIndex (1,7,9),true,(22623/200000)⟩, ⟨areaIndex (1,5,7),true,(44889/250000)⟩, ⟨areaIndex (0,5,8),true,(514/3125)⟩,
   ⟨areaIndex (2,3,4),true,(153439/1000000)⟩, ⟨areaIndex (4,8,9),true,(12283/125000)⟩, ⟨areaIndex (2,4,8),true,(74389/500000)⟩,
   ⟨areaIndex (0,3,4),true,(59769/250000)⟩, ⟨areaIndex (3,5,9),true,(54709/250000)⟩, ⟨areaIndex (2,4,7),true,(65381/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 8,[194, 17, 12, 193, 203, 190, 44],⟨areaIndex (5,8,9),true,(171747/1000000)⟩⟩, .regular ⟨.polynomial 35,[7, 189, 197, 34, 24, 41, 153],⟨areaIndex (4,7,9),true,(92221/500000)⟩⟩,
   .regular ⟨.polynomial 36,[15, 222, 3],⟨areaIndex (0,2,3),true,(60491/200000)⟩⟩, .regular ⟨.polynomial 9,[220, 8, 193],⟨areaIndex (0,4,5),true,(4381/12500)⟩⟩,
   .regular ⟨.polynomial 37,[6, 219, 2],⟨areaIndex (0,4,9),true,(57931/125000)⟩⟩, .regular ⟨.polynomial 10,[195, 12, 4],⟨areaIndex (4,5,9),true,(363011/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[29],⟨areaIndex (2,4,9),false,(300971/1000000)⟩⟩, .regular ⟨.polynomial 12,[23],⟨areaIndex (4,5,9),false,(175423/250000)⟩⟩,
   .regular ⟨.polynomial 14,[4],⟨areaIndex (0,2,5),true,(4381/12500)⟩⟩, .regular ⟨.polynomial 16,[15],⟨areaIndex (2,4,5),false,(846561/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[33],⟨areaIndex (2,3,4),false,(300971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[25, 12, 231, 24, 7, 34, 207],⟨areaIndex (4,5,7),true,(167169/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(167169/500000)⟩, ⟨areaIndex (2,3,4),false,(300971/1000000)⟩, ⟨areaIndex (2,4,5),false,(846561/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(4381/12500)⟩, ⟨areaIndex (4,5,9),false,(175423/250000)⟩, ⟨areaIndex (2,4,9),false,(300971/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(363011/1000000)⟩, ⟨areaIndex (0,4,9),true,(57931/125000)⟩, ⟨areaIndex (0,4,5),true,(4381/12500)⟩,
   ⟨areaIndex (0,2,3),true,(60491/200000)⟩, ⟨areaIndex (4,7,9),true,(92221/500000)⟩, ⟨areaIndex (5,8,9),true,(171747/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[26, 13, 232, 25, 229, 20, 207],⟨areaIndex (4,7,8),true,(99233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[27, 14, 233, 26, 18, 30, 206],⟨areaIndex (5,7,8),true,(7853/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[160, 211, 48, 27, 35, 217, 51],⟨areaIndex (3,7,9),true,(25139/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[196, 205, 20, 232, 46, 223, 19],⟨areaIndex (1,7,8),true,(53359/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[197, 206, 21, 233, 13, 22, 221],⟨areaIndex (2,3,8),true,(102281/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[198, 207, 22, 234, 8, 7],⟨areaIndex (2,5,8),false,(18773/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[199, 208, 23, 235, 39, 212, 28],⟨areaIndex (3,8,9),true,(3359/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[200, 209, 24, 236, 14, 13],⟨areaIndex (4,8,9),true,(19883/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[45, 46, 235, 54, 250, 39, 231],⟨areaIndex (1,2,7),true,(120587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[199, 32, 229, 0, 49, 48, 238],⟨areaIndex (0,7,8),true,(13163/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[198, 22, 26, 231, 233, 225, 38],⟨areaIndex (2,7,9),true,(112323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[197, 211, 26, 27, 41, 219, 217],⟨areaIndex (3,4,7),true,(137417/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(137417/1000000)⟩, ⟨areaIndex (2,7,9),true,(112323/1000000)⟩, ⟨areaIndex (0,7,8),true,(13163/100000)⟩,
   ⟨areaIndex (1,2,7),true,(120587/1000000)⟩, ⟨areaIndex (4,8,9),true,(19883/200000)⟩, ⟨areaIndex (3,8,9),true,(3359/25000)⟩,
   ⟨areaIndex (2,5,8),false,(18773/31250)⟩, ⟨areaIndex (2,3,8),true,(102281/500000)⟩, ⟨areaIndex (1,7,8),true,(53359/500000)⟩,
   ⟨areaIndex (3,7,9),true,(25139/200000)⟩, ⟨areaIndex (5,7,8),true,(7853/62500)⟩, ⟨areaIndex (4,7,8),true,(99233/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[176, 24, 224, 25, 254, 46, 251],⟨areaIndex (0,1,7),true,(15067/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[15, 215, 42, 33, 16, 21],⟨areaIndex (0,5,8),true,(166847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[8, 12, 223, 226, 231, 9],⟨areaIndex (2,3,7),true,(24537/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 13, 224, 227, 50, 35],⟨areaIndex (2,4,7),true,(131249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[196, 218, 221, 223, 50, 52, 255],⟨areaIndex (0,1,8),true,(71627/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[197, 219, 222, 224, 26, 252, 20],⟨areaIndex (0,2,8),true,(348641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[198, 220, 223, 225, 15, 28, 218],⟨areaIndex (7,8,9),true,(113233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[23, 30, 11, 221, 211, 210],⟨areaIndex (0,8,9),false,(190781/250000)⟩⟩,
   .support 17 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [54, 209] ⟨areaIndex (0,1,4),true,(2351/12500)⟩, .regular ⟨.polynomial 18,[230, 20],⟨areaIndex (2,4,5),true,(699083/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[9, 254, 243],⟨areaIndex (0,1,3),true,(38317/125000)⟩⟩, .regular ⟨.polynomial 20,[255, 250, 20],⟨areaIndex (0,3,9),true,(62339/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(62339/200000)⟩, ⟨areaIndex (0,1,3),true,(38317/125000)⟩, ⟨areaIndex (2,4,5),true,(699083/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(2351/12500)⟩, ⟨areaIndex (0,8,9),false,(190781/250000)⟩, ⟨areaIndex (7,8,9),true,(113233/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(348641/1000000)⟩, ⟨areaIndex (0,1,8),true,(71627/500000)⟩, ⟨areaIndex (2,4,7),true,(131249/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(24537/250000)⟩, ⟨areaIndex (0,5,8),true,(166847/1000000)⟩, ⟨areaIndex (0,1,7),true,(15067/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 21,[253, 10, 226],⟨areaIndex (0,4,5),true,(352847/1000000)⟩⟩, .regular ⟨.polynomial 22,[16, 21, 234],⟨areaIndex (1,2,8),true,(64061/200000)⟩⟩,
   .regular ⟨.polynomial 24,[238, 235, 24],⟨areaIndex (2,5,8),true,(9739/31250)⟩⟩, .regular ⟨.polynomial 25,[239, 16, 227],⟨areaIndex (2,5,9),true,(298323/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[230, 20, 39],⟨areaIndex (4,5,9),true,(182081/500000)⟩⟩, .regular ⟨.polynomial 38,[225, 193, 32, 47, 7],⟨areaIndex (0,2,3),false,(829463/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[265, 242, 33, 14, 32],⟨areaIndex (0,2,7),true,(113417/1000000)⟩⟩, .regular ⟨.polynomial 2,[49, 3, 246, 9, 195],⟨areaIndex (2,4,9),true,(7683/50000)⟩⟩,
   .regular ⟨.polynomial 3,[10, 241, 52, 244, 26],⟨areaIndex (2,4,7),true,(131257/1000000)⟩⟩, .regular ⟨.polynomial 27,[250, 239, 248, 241, 34],⟨areaIndex (3,5,9),true,(27363/125000)⟩⟩,
   .regular ⟨.polynomial 28,[269, 242, 9, 52, 36],⟨areaIndex (0,3,4),true,(241193/1000000)⟩⟩, .regular ⟨.polynomial 4,[270, 237, 264, 13, 228],⟨areaIndex (2,4,8),true,(9299/62500)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(9299/62500)⟩, ⟨areaIndex (0,3,4),true,(241193/1000000)⟩, ⟨areaIndex (3,5,9),true,(27363/125000)⟩,
   ⟨areaIndex (2,4,7),true,(131257/1000000)⟩, ⟨areaIndex (2,4,9),true,(7683/50000)⟩, ⟨areaIndex (0,2,7),true,(113417/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(829463/1000000)⟩, ⟨areaIndex (4,5,9),true,(182081/500000)⟩, ⟨areaIndex (2,5,9),true,(298323/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(9739/31250)⟩, ⟨areaIndex (1,2,8),true,(64061/200000)⟩, ⟨areaIndex (0,4,5),true,(352847/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 41,[265, 7, 43, 238, 229],⟨areaIndex (4,8,9),true,(99553/1000000)⟩⟩, .regular ⟨.polynomial 29,[15, 243, 5, 245, 41],⟨areaIndex (2,3,4),true,(153751/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[41, 240, 13, 11, 40],⟨areaIndex (0,5,8),true,(168397/1000000)⟩⟩, .regular ⟨.polynomial 7,[17, 26, 14, 30, 42, 259, 235],⟨areaIndex (1,5,7),true,(36277/200000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 252, 28, 43, 272, 18, 204],⟨areaIndex (0,4,7),true,(94041/500000)⟩⟩, .regular ⟨.polynomial 34,[3, 241, 247, 253, 256, 41, 46],⟨areaIndex (3,5,7),true,(44889/250000)⟩⟩,
   .regular ⟨.polynomial 8,[248, 15, 10, 247, 257, 244, 43],⟨areaIndex (5,8,9),true,(172517/1000000)⟩⟩, .regular ⟨.polynomial 35,[5, 243, 251, 32, 21, 40, 207],⟨areaIndex (4,7,9),true,(18517/100000)⟩⟩,
   .regular ⟨.polynomial 36,[13, 276, 29],⟨areaIndex (0,2,3),true,(60913/200000)⟩⟩, .regular ⟨.polynomial 9,[274, 6, 247],⟨areaIndex (0,4,5),true,(354397/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 273, 2],⟨areaIndex (0,4,9),true,(116563/250000)⟩⟩, .regular ⟨.polynomial 10,[249, 10, 4],⟨areaIndex (4,5,9),true,(36507/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(36507/100000)⟩, ⟨areaIndex (0,4,9),true,(116563/250000)⟩, ⟨areaIndex (0,4,5),true,(354397/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(60913/200000)⟩, ⟨areaIndex (4,7,9),true,(18517/100000)⟩, ⟨areaIndex (5,8,9),true,(172517/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(44889/250000)⟩, ⟨areaIndex (0,4,7),true,(94041/500000)⟩, ⟨areaIndex (1,5,7),true,(36277/200000)⟩,
   ⟨areaIndex (0,5,8),true,(168397/1000000)⟩, ⟨areaIndex (2,3,4),true,(153751/1000000)⟩, ⟨areaIndex (4,8,9),true,(99553/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 11,[26],⟨areaIndex (2,4,9),false,(300917/1000000)⟩⟩, .regular ⟨.polynomial 12,[21],⟨areaIndex (4,5,9),false,(701677/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[4],⟨areaIndex (0,2,5),true,(354397/1000000)⟩⟩, .regular ⟨.polynomial 16,[13],⟨areaIndex (2,4,5),false,(846249/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[30],⟨areaIndex (2,3,4),false,(300917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[23, 38, 285, 22, 7, 31, 261],⟨areaIndex (4,5,7),true,(335021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[24, 39, 286, 23, 283, 18, 261],⟨areaIndex (4,7,8),true,(49627/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[25, 40, 287, 24, 16, 28, 260],⟨areaIndex (5,7,8),true,(31609/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[214, 265, 46, 25, 32, 271, 49],⟨areaIndex (3,7,9),true,(31479/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[250, 259, 18, 286, 44, 277, 17],⟨areaIndex (1,7,8),true,(1671/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[251, 260, 19, 287, 13, 20, 275],⟨areaIndex (2,3,8),true,(205053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[252, 261, 20, 288, 8, 7],⟨areaIndex (2,5,8),false,(150007/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(150007/250000)⟩, ⟨areaIndex (2,3,8),true,(205053/1000000)⟩, ⟨areaIndex (1,7,8),true,(1671/15625)⟩,
   ⟨areaIndex (3,7,9),true,(31479/250000)⟩, ⟨areaIndex (5,7,8),true,(31609/250000)⟩, ⟨areaIndex (4,7,8),true,(49627/500000)⟩,
   ⟨areaIndex (4,5,7),true,(335021/1000000)⟩, ⟨areaIndex (2,3,4),false,(300917/1000000)⟩, ⟨areaIndex (2,4,5),false,(846249/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(354397/1000000)⟩, ⟨areaIndex (4,5,9),false,(701677/1000000)⟩, ⟨areaIndex (2,4,9),false,(300917/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[253, 262, 21, 289, 36, 266, 26],⟨areaIndex (3,8,9),true,(134451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[254, 263, 22, 290, 14, 13],⟨areaIndex (4,8,9),true,(1/10)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[42, 43, 289, 52, 304, 36, 285],⟨areaIndex (1,2,7),true,(120701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[253, 30, 283, 0, 46, 45, 292],⟨areaIndex (0,7,8),true,(66141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[252, 22, 24, 285, 287, 279, 36],⟨areaIndex (2,7,9),true,(28081/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[229, 23, 277, 50, 307, 42, 304],⟨areaIndex (0,1,7),true,(120543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[14, 268, 39, 30, 15, 20],⟨areaIndex (0,5,8),true,(8473/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[7, 11, 276, 279, 284, 8],⟨areaIndex (2,3,7),true,(98339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 12, 277, 280, 46, 32],⟨areaIndex (2,4,7),true,(131413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[249, 271, 274, 276, 46, 48, 308],⟨areaIndex (0,1,8),true,(71651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[250, 272, 275, 277, 25, 305, 19],⟨areaIndex (0,2,8),true,(175351/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[251, 273, 276, 278, 14, 27, 271],⟨areaIndex (7,8,9),true,(28347/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(28347/250000)⟩, ⟨areaIndex (0,2,8),true,(175351/500000)⟩, ⟨areaIndex (0,1,8),true,(71651/500000)⟩,
   ⟨areaIndex (2,4,7),true,(131413/1000000)⟩, ⟨areaIndex (2,3,7),true,(98339/1000000)⟩, ⟨areaIndex (0,5,8),true,(8473/50000)⟩,
   ⟨areaIndex (0,1,7),true,(120543/1000000)⟩, ⟨areaIndex (2,7,9),true,(28081/250000)⟩, ⟨areaIndex (0,7,8),true,(66141/500000)⟩,
   ⟨areaIndex (1,2,7),true,(120701/1000000)⟩, ⟨areaIndex (4,8,9),true,(1/10)⟩, ⟨areaIndex (3,8,9),true,(134451/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[22, 29, 10, 274, 264, 263],⟨areaIndex (0,8,9),false,(381561/500000)⟩⟩, .support 17 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [50, 262] ⟨areaIndex (0,1,4),true,(188111/1000000)⟩,
   .regular ⟨.polynomial 18,[283, 19],⟨areaIndex (2,4,5),true,(21847/31250)⟩⟩, .regular ⟨.polynomial 19,[9, 307, 296],⟨areaIndex (0,1,3),true,(306543/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[308, 303, 19],⟨areaIndex (0,3,9),true,(77979/250000)⟩⟩, .regular ⟨.polynomial 21,[306, 10, 279],⟨areaIndex (0,4,5),true,(17773/50000)⟩⟩,
   .regular ⟨.polynomial 22,[15, 20, 287],⟨areaIndex (1,2,8),true,(64129/200000)⟩⟩, .regular ⟨.polynomial 24,[291, 288, 23],⟨areaIndex (2,5,8),true,(78109/250000)⟩⟩,
   .regular ⟨.polynomial 25,[292, 15, 280],⟨areaIndex (2,5,9),true,(74581/250000)⟩⟩, .regular ⟨.polynomial 38,[277, 245, 30, 43, 6],⟨areaIndex (0,2,3),false,(828421/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[317, 294, 31, 13, 30],⟨areaIndex (0,2,7),true,(22827/200000)⟩⟩, .regular ⟨.polynomial 2,[45, 2, 298, 8, 247],⟨areaIndex (2,4,9),true,(2403/15625)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(2403/15625)⟩, ⟨areaIndex (0,2,7),true,(22827/200000)⟩, ⟨areaIndex (0,2,3),false,(828421/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(74581/250000)⟩, ⟨areaIndex (2,5,8),true,(78109/250000)⟩, ⟨areaIndex (1,2,8),true,(64129/200000)⟩,
   ⟨areaIndex (0,4,5),true,(17773/50000)⟩, ⟨areaIndex (0,3,9),true,(77979/250000)⟩, ⟨areaIndex (0,1,3),true,(306543/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(21847/31250)⟩, ⟨areaIndex (0,1,4),true,(188111/1000000)⟩, ⟨areaIndex (0,8,9),false,(381561/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 3,[9, 293, 48, 296, 24],⟨areaIndex (2,4,7),true,(16427/125000)⟩⟩, .regular ⟨.polynomial 27,[302, 291, 300, 293, 32],⟨areaIndex (3,5,9),true,(218943/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[321, 288, 315, 11, 279],⟨areaIndex (2,4,8),true,(148787/1000000)⟩⟩, .regular ⟨.polynomial 29,[12, 293, 3, 295, 37],⟨areaIndex (2,3,4),true,(153809/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[37, 290, 10, 8, 36],⟨areaIndex (0,5,8),true,(170183/1000000)⟩⟩, .regular ⟨.polynomial 7,[14, 23, 11, 26, 38, 309, 285],⟨areaIndex (1,5,7),true,(182213/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 290, 296, 302, 305, 36, 41],⟨areaIndex (3,5,7),true,(179817/1000000)⟩⟩, .regular ⟨.polynomial 35,[3, 291, 299, 26, 16, 34, 255],⟨areaIndex (4,7,9),true,(46349/250000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 324, 24],⟨areaIndex (0,2,3),true,(152737/500000)⟩⟩, .regular ⟨.polynomial 9,[322, 4, 295],⟨areaIndex (0,4,5),true,(356183/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[13],⟨areaIndex (4,5,9),false,(175419/250000)⟩⟩, .regular ⟨.polynomial 14,[1],⟨areaIndex (0,2,5),true,(356183/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(356183/1000000)⟩, ⟨areaIndex (4,5,9),false,(175419/250000)⟩, ⟨areaIndex (0,4,5),true,(356183/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(152737/500000)⟩, ⟨areaIndex (4,7,9),true,(46349/250000)⟩, ⟨areaIndex (3,5,7),true,(179817/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(182213/1000000)⟩, ⟨areaIndex (0,5,8),true,(170183/1000000)⟩, ⟨areaIndex (2,3,4),true,(153809/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(148787/1000000)⟩, ⟨areaIndex (3,5,9),true,(218943/1000000)⟩, ⟨areaIndex (2,4,7),true,(16427/125000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 16,[8],⟨areaIndex (2,4,5),false,(846191/1000000)⟩⟩, .regular ⟨.polynomial 16,[22],⟨areaIndex (2,3,4),false,(9403/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[16, 30, 330, 15, 327, 11, 305],⟨areaIndex (4,7,8),true,(49631/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[17, 31, 331, 16, 10, 19, 304],⟨areaIndex (5,7,8),true,(31699/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[258, 309, 36, 17, 23, 315, 39],⟨areaIndex (3,7,9),true,(25199/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[294, 303, 12, 330, 35, 321, 11],⟨areaIndex (1,7,8),true,(26761/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[295, 304, 13, 331, 9, 14, 319],⟨areaIndex (2,3,8),true,(205207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[296, 305, 14, 332, 7, 6],⟨areaIndex (2,5,8),false,(599769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[297, 306, 15, 333, 27, 310, 18],⟨areaIndex (3,8,9),true,(134483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[32, 33, 332, 41, 347, 26, 328],⟨areaIndex (1,2,7),true,(60371/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[296, 21, 326, 0, 36, 35, 335],⟨areaIndex (0,7,8),true,(132549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[271, 16, 319, 39, 349, 31, 346],⟨areaIndex (0,1,7),true,(3767/31250)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(3767/31250)⟩, ⟨areaIndex (0,7,8),true,(132549/1000000)⟩, ⟨areaIndex (1,2,7),true,(60371/500000)⟩,
   ⟨areaIndex (3,8,9),true,(134483/1000000)⟩, ⟨areaIndex (2,5,8),false,(599769/1000000)⟩, ⟨areaIndex (2,3,8),true,(205207/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(26761/250000)⟩, ⟨areaIndex (3,7,9),true,(25199/200000)⟩, ⟨areaIndex (5,7,8),true,(31699/250000)⟩,
   ⟨areaIndex (4,7,8),true,(49631/500000)⟩, ⟨areaIndex (2,3,4),false,(9403/31250)⟩, ⟨areaIndex (2,4,5),false,(846191/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[11, 310, 28, 21, 12, 14],⟨areaIndex (0,5,8),true,(85329/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[5, 9, 318, 321, 326, 6],⟨areaIndex (2,3,7),true,(49203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 10, 319, 322, 35, 23],⟨areaIndex (2,4,7),true,(131473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[291, 313, 316, 318, 35, 37, 350],⟨areaIndex (0,1,8),true,(35827/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[292, 314, 317, 319, 19, 347, 16],⟨areaIndex (0,2,8),true,(175803/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[293, 315, 318, 320, 12, 21, 313],⟨areaIndex (7,8,9),true,(56719/500000)⟩⟩,
   .support 17 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [38, 303] ⟨areaIndex (0,1,4),true,(37623/200000)⟩, .regular ⟨.polynomial 18,[324, 16],⟨areaIndex (2,4,5),true,(87389/125000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 348, 337],⟨areaIndex (0,1,3),true,(19159/62500)⟩⟩, .regular ⟨.polynomial 20,[349, 344, 16],⟨areaIndex (0,3,9),true,(62399/200000)⟩⟩,
   .regular ⟨.polynomial 21,[347, 9, 320],⟨areaIndex (0,4,5),true,(178329/500000)⟩⟩, .regular ⟨.polynomial 22,[13, 17, 328],⟨areaIndex (1,2,8),true,(160393/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(160393/500000)⟩, ⟨areaIndex (0,4,5),true,(178329/500000)⟩, ⟨areaIndex (0,3,9),true,(62399/200000)⟩,
   ⟨areaIndex (0,1,3),true,(19159/62500)⟩, ⟨areaIndex (2,4,5),true,(87389/125000)⟩, ⟨areaIndex (0,1,4),true,(37623/200000)⟩,
   ⟨areaIndex (7,8,9),true,(56719/500000)⟩, ⟨areaIndex (0,2,8),true,(175803/500000)⟩, ⟨areaIndex (0,1,8),true,(35827/250000)⟩,
   ⟨areaIndex (2,4,7),true,(131473/1000000)⟩, ⟨areaIndex (2,3,7),true,(49203/500000)⟩, ⟨areaIndex (0,5,8),true,(85329/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 24,[332, 329, 20],⟨areaIndex (2,5,8),true,(78199/250000)⟩⟩, .regular ⟨.polynomial 38,[317, 285, 25, 33, 5],⟨areaIndex (0,2,3),false,(827989/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[357, 334, 26, 11, 25],⟨areaIndex (0,2,7),true,(57223/500000)⟩⟩, .regular ⟨.polynomial 2,[35, 42, 338, 7, 287],⟨areaIndex (2,4,9),true,(153817/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[8, 333, 37, 336, 20],⟨areaIndex (2,4,7),true,(65737/500000)⟩⟩, .regular ⟨.polynomial 27,[342, 331, 340, 333, 27],⟨areaIndex (3,5,9),true,(109479/500000)⟩⟩,
   .regular ⟨.polynomial 4,[361, 328, 355, 10, 319],⟨areaIndex (2,4,8),true,(37197/250000)⟩⟩, .regular ⟨.polynomial 29,[11, 333, 3, 335, 32],⟨areaIndex (2,3,4),true,(7691/50000)⟩⟩,
   .regular ⟨.polynomial 30,[32, 330, 9, 7, 31],⟨areaIndex (0,5,8),true,(34197/200000)⟩⟩, .regular ⟨.polynomial 7,[13, 21, 10, 23, 33, 349, 325],⟨areaIndex (1,5,7),true,(36517/200000)⟩⟩,
   .regular ⟨.polynomial 35,[2, 330, 338, 65, 14, 29, 294],⟨areaIndex (4,7,9),true,(46369/250000)⟩⟩, .regular ⟨.polynomial 36,[8, 363, 21],⟨areaIndex (0,2,3),true,(76463/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(76463/250000)⟩, ⟨areaIndex (4,7,9),true,(46369/250000)⟩, ⟨areaIndex (1,5,7),true,(36517/200000)⟩,
   ⟨areaIndex (0,5,8),true,(34197/200000)⟩, ⟨areaIndex (2,3,4),true,(7691/50000)⟩, ⟨areaIndex (2,4,8),true,(37197/250000)⟩,
   ⟨areaIndex (3,5,9),true,(109479/500000)⟩, ⟨areaIndex (2,4,7),true,(65737/500000)⟩, ⟨areaIndex (2,4,9),true,(153817/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(57223/500000)⟩, ⟨areaIndex (0,2,3),false,(827989/1000000)⟩, ⟨areaIndex (2,5,8),true,(78199/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 9,[361, 3, 334],⟨areaIndex (0,4,5),true,(71397/200000)⟩⟩, .regular ⟨.polynomial 14,[0],⟨areaIndex (0,2,5),true,(71397/200000)⟩⟩,
   .regular ⟨.polynomial 16,[6],⟨areaIndex (2,4,5),false,(42309/50000)⟩⟩, .regular ⟨.polynomial 16,[19],⟨areaIndex (2,3,4),false,(37611/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[14, 26, 368, 13, 365, 9, 343],⟨areaIndex (4,7,8),true,(49633/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[15, 27, 369, 14, 8, 16, 342],⟨areaIndex (5,7,8),true,(31739/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[296, 347, 31, 15, 20, 353, 33],⟨areaIndex (3,7,9),true,(126027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[332, 341, 10, 368, 31, 359, 9],⟨areaIndex (1,7,8),true,(107089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[333, 342, 11, 369, 8, 12, 357],⟨areaIndex (2,3,8),true,(10263/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[334, 343, 12, 370, 7, 6],⟨areaIndex (2,5,8),false,(37479/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[335, 344, 13, 371, 24, 348, 16],⟨areaIndex (3,8,9),true,(67247/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[70, 29, 370, 36, 385, 23, 366],⟨areaIndex (1,2,7),true,(120759/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(120759/1000000)⟩, ⟨areaIndex (3,8,9),true,(67247/500000)⟩, ⟨areaIndex (2,5,8),false,(37479/62500)⟩,
   ⟨areaIndex (2,3,8),true,(10263/50000)⟩, ⟨areaIndex (1,7,8),true,(107089/1000000)⟩, ⟨areaIndex (3,7,9),true,(126027/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(31739/250000)⟩, ⟨areaIndex (4,7,8),true,(49633/500000)⟩, ⟨areaIndex (2,3,4),false,(37611/125000)⟩,
   ⟨areaIndex (2,4,5),false,(42309/50000)⟩, ⟨areaIndex (0,2,5),true,(71397/200000)⟩, ⟨areaIndex (0,4,5),true,(71397/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[334, 19, 364, 0, 32, 31, 373],⟨areaIndex (0,7,8),true,(66331/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[10, 347, 24, 18, 11, 12],⟨areaIndex (0,5,8),true,(42799/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[4, 8, 355, 358, 363, 5],⟨areaIndex (2,3,7),true,(98431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 9, 356, 359, 31, 20],⟨areaIndex (2,4,7),true,(65749/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[328, 350, 353, 355, 31, 33, 387],⟨areaIndex (0,1,8),true,(143309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[329, 351, 354, 356, 17, 384, 15],⟨areaIndex (0,2,8),true,(351991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[330, 352, 355, 357, 11, 19, 350],⟨areaIndex (7,8,9),true,(7091/62500)⟩⟩, .regular ⟨.polynomial 18,[360, 14],⟨areaIndex (2,4,5),true,(174779/250000)⟩⟩,
   .regular ⟨.polynomial 20,[384, 379, 13],⟨areaIndex (0,3,9),true,(312027/1000000)⟩⟩, .regular ⟨.polynomial 21,[382, 7, 355],⟨areaIndex (0,4,5),true,(89299/250000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 14, 363],⟨areaIndex (1,2,8),true,(20053/62500)⟩⟩, .regular ⟨.polynomial 24,[367, 364, 17],⟨areaIndex (2,5,8),true,(78239/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(78239/250000)⟩, ⟨areaIndex (1,2,8),true,(20053/62500)⟩, ⟨areaIndex (0,4,5),true,(89299/250000)⟩,
   ⟨areaIndex (0,3,9),true,(312027/1000000)⟩, ⟨areaIndex (2,4,5),true,(174779/250000)⟩, ⟨areaIndex (7,8,9),true,(7091/62500)⟩,
   ⟨areaIndex (0,2,8),true,(351991/1000000)⟩, ⟨areaIndex (0,1,8),true,(143309/1000000)⟩, ⟨areaIndex (2,4,7),true,(65749/500000)⟩,
   ⟨areaIndex (2,3,7),true,(98431/1000000)⟩, ⟨areaIndex (0,5,8),true,(42799/250000)⟩, ⟨areaIndex (0,7,8),true,(66331/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 38,[352, 320, 22, 28, 4],⟨areaIndex (0,2,3),false,(413901/500000)⟩⟩, .regular ⟨.polynomial 26,[392, 369, 23, 9, 22],⟨areaIndex (0,2,7),true,(57291/500000)⟩⟩,
   .regular ⟨.polynomial 2,[30, 77, 373, 6, 322],⟨areaIndex (2,4,9),true,(76911/500000)⟩⟩, .regular ⟨.polynomial 27,[376, 365, 374, 367, 23],⟨areaIndex (3,5,9),true,(54741/250000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 366, 1, 368, 65],⟨areaIndex (2,3,4),true,(153823/1000000)⟩⟩, .regular ⟨.polynomial 30,[27, 363, 7, 5, 26],⟨areaIndex (0,5,8),true,(85671/500000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 54, 8, 18, 28, 382, 358],⟨areaIndex (1,5,7),true,(182751/1000000)⟩⟩, .regular ⟨.polynomial 35,[2, 363, 371, 98, 11, 24, 327],⟨areaIndex (4,7,9),true,(46377/250000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 396, 17],⟨areaIndex (0,2,3),true,(306013/1000000)⟩⟩, .regular ⟨.polynomial 9,[394, 3, 367],⟨areaIndex (0,4,5),true,(178671/500000)⟩⟩,
   .regular ⟨.polynomial 14,[0],⟨areaIndex (0,2,5),true,(178671/500000)⟩⟩, .regular ⟨.polynomial 16,[6],⟨areaIndex (2,4,5),false,(846177/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(846177/1000000)⟩, ⟨areaIndex (0,2,5),true,(178671/500000)⟩, ⟨areaIndex (0,4,5),true,(178671/500000)⟩,
   ⟨areaIndex (0,2,3),true,(306013/1000000)⟩, ⟨areaIndex (4,7,9),true,(46377/250000)⟩, ⟨areaIndex (1,5,7),true,(182751/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(85671/500000)⟩, ⟨areaIndex (2,3,4),true,(153823/1000000)⟩, ⟨areaIndex (3,5,9),true,(54741/250000)⟩,
   ⟨areaIndex (2,4,9),true,(76911/500000)⟩, ⟨areaIndex (0,2,7),true,(57291/500000)⟩, ⟨areaIndex (0,2,3),false,(413901/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[11, 21, 400, 10, 397, 41, 375],⟨areaIndex (4,7,8),true,(99267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[12, 22, 401, 11, 7, 13, 374],⟨areaIndex (5,7,8),true,(63513/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[328, 379, 25, 12, 17, 385, 27],⟨areaIndex (3,7,9),true,(3151/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[364, 373, 9, 400, 63, 391, 8],⟨areaIndex (1,7,8),true,(107109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[365, 374, 10, 401, 7, 11, 389],⟨areaIndex (2,3,8),true,(102641/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[366, 375, 11, 402, 6, 5],⟨areaIndex (2,5,8),false,(599619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[367, 376, 12, 403, 21, 380, 14],⟨areaIndex (3,8,9),true,(134499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[102, 24, 402, 30, 417, 20, 398],⟨areaIndex (1,2,7),true,(120767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[366, 28, 396, 0, 27, 26, 405],⟨areaIndex (0,7,8),true,(13271/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[9, 379, 21, 50, 10, 11],⟨areaIndex (0,5,8),true,(34287/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[4, 8, 387, 390, 395, 5],⟨areaIndex (2,3,7),true,(49221/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 9, 388, 391, 27, 52],⟨areaIndex (2,4,7),true,(32877/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(32877/250000)⟩, ⟨areaIndex (2,3,7),true,(49221/500000)⟩, ⟨areaIndex (0,5,8),true,(34287/200000)⟩,
   ⟨areaIndex (0,7,8),true,(13271/100000)⟩, ⟨areaIndex (1,2,7),true,(120767/1000000)⟩, ⟨areaIndex (3,8,9),true,(134499/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(599619/1000000)⟩, ⟨areaIndex (2,3,8),true,(102641/500000)⟩, ⟨areaIndex (1,7,8),true,(107109/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(3151/25000)⟩, ⟨areaIndex (5,7,8),true,(63513/500000)⟩, ⟨areaIndex (4,7,8),true,(99267/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[360, 382, 385, 387, 9, 16, 380],⟨areaIndex (7,8,9),true,(113463/1000000)⟩⟩, .regular ⟨.polynomial 18,[390, 12],⟨areaIndex (2,4,5),true,(699117/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[414, 409, 11],⟨areaIndex (0,3,9),true,(7801/25000)⟩⟩, .regular ⟨.polynomial 21,[412, 5, 385],⟨areaIndex (0,4,5),true,(71487/200000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 12, 393],⟨areaIndex (1,2,8),true,(80219/250000)⟩⟩, .regular ⟨.polynomial 24,[397, 394, 15],⟨areaIndex (2,5,8),true,(156513/500000)⟩⟩,
   .regular ⟨.polynomial 38,[382, 350, 19, 25, 4],⟨areaIndex (0,2,3),false,(827721/1000000)⟩⟩, .regular ⟨.polynomial 26,[422, 399, 20, 7, 19],⟨areaIndex (0,2,7),true,(57321/500000)⟩⟩,
   .regular ⟨.polynomial 30,[21, 390, 4, 2, 20],⟨areaIndex (0,5,8),true,(171499/1000000)⟩⟩, .regular ⟨.polynomial 7,[7, 81, 5, 13, 22, 409, 385],⟨areaIndex (1,5,7),true,(7313/40000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 422, 11],⟨areaIndex (0,2,3),true,(76521/250000)⟩⟩, .regular ⟨.polynomial 9,[420, 2, 393],⟨areaIndex (0,4,5),true,(357499/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(357499/1000000)⟩, ⟨areaIndex (0,2,3),true,(76521/250000)⟩, ⟨areaIndex (1,5,7),true,(7313/40000)⟩,
   ⟨areaIndex (0,5,8),true,(171499/1000000)⟩, ⟨areaIndex (0,2,7),true,(57321/500000)⟩, ⟨areaIndex (0,2,3),false,(827721/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(156513/500000)⟩, ⟨areaIndex (1,2,8),true,(80219/250000)⟩, ⟨areaIndex (0,4,5),true,(71487/200000)⟩,
   ⟨areaIndex (0,3,9),true,(7801/25000)⟩, ⟨areaIndex (2,4,5),true,(699117/1000000)⟩, ⟨areaIndex (7,8,9),true,(113463/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 14,[0],⟨areaIndex (0,2,5),true,(357499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[6, 14, 425, 5, 422, 66, 400],⟨areaIndex (4,7,8),true,(24817/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[7, 15, 426, 6, 5, 8, 399],⟨areaIndex (5,7,8),true,(127057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[353, 404, 18, 7, 12, 410, 20],⟨areaIndex (3,7,9),true,(25209/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[389, 398, 7, 425, 88, 416, 6],⟨areaIndex (1,7,8),true,(53559/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[390, 399, 8, 426, 6, 36, 414],⟨areaIndex (2,3,8),true,(205291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[391, 400, 9, 427, 5, 30],⟨areaIndex (2,5,8),false,(1499/2500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[126, 18, 426, 22, 441, 14, 422],⟨areaIndex (1,2,7),true,(12077/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[32, 402, 14, 73, 7, 8],⟨areaIndex (0,5,8),true,(8577/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[2, 6, 410, 413, 418, 3],⟨areaIndex (2,3,7),true,(98447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[3, 7, 411, 414, 20, 75],⟨areaIndex (2,4,7),true,(16439/125000)⟩⟩, .regular ⟨.polynomial 18,[412, 9],⟨areaIndex (2,4,5),true,(349559/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(349559/500000)⟩, ⟨areaIndex (2,4,7),true,(16439/125000)⟩, ⟨areaIndex (2,3,7),true,(98447/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(8577/50000)⟩, ⟨areaIndex (1,2,7),true,(12077/100000)⟩, ⟨areaIndex (2,5,8),false,(1499/2500)⟩,
   ⟨areaIndex (2,3,8),true,(205291/1000000)⟩, ⟨areaIndex (1,7,8),true,(53559/500000)⟩, ⟨areaIndex (3,7,9),true,(25209/200000)⟩,
   ⟨areaIndex (5,7,8),true,(127057/1000000)⟩, ⟨areaIndex (4,7,8),true,(24817/250000)⟩, ⟨areaIndex (0,2,5),true,(357499/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 20,[436, 431, 8],⟨areaIndex (0,3,9),true,(62409/200000)⟩⟩, .regular ⟨.polynomial 21,[434, 4, 407],⟨areaIndex (0,4,5),true,(17877/50000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 9, 415],⟨areaIndex (1,2,8),true,(40111/125000)⟩⟩, .regular ⟨.polynomial 24,[419, 416, 12],⟨areaIndex (2,5,8),true,(313057/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[404, 372, 15, 47, 4],⟨areaIndex (0,2,3),false,(165537/200000)⟩⟩, .regular ⟨.polynomial 26,[444, 421, 16, 6, 41],⟨areaIndex (0,2,7),true,(114669/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[17, 412, 4, 2, 42],⟨areaIndex (0,5,8),true,(171569/1000000)⟩⟩, .regular ⟨.polynomial 7,[7, 103, 5, 11, 18, 431, 407],⟨areaIndex (1,5,7),true,(182857/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[441, 1, 414],⟨areaIndex (0,4,5),true,(357569/1000000)⟩⟩, .regular ⟨.polynomial 14,[0],⟨areaIndex (0,2,5),true,(357569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[5, 12, 446, 4, 1, 10, 422],⟨areaIndex (4,5,7),true,(6711/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[408, 417, 4, 444, 107, 435, 3],⟨areaIndex (1,7,8),true,(53561/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(53561/500000)⟩, ⟨areaIndex (4,5,7),true,(6711/20000)⟩, ⟨areaIndex (0,2,5),true,(357569/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(357569/1000000)⟩, ⟨areaIndex (1,5,7),true,(182857/1000000)⟩, ⟨areaIndex (0,5,8),true,(171569/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(114669/1000000)⟩, ⟨areaIndex (0,2,3),false,(165537/200000)⟩, ⟨areaIndex (2,5,8),true,(313057/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(40111/125000)⟩, ⟨areaIndex (0,4,5),true,(17877/50000)⟩, ⟨areaIndex (0,3,9),true,(62409/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(357569/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(62409/200000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(40111/125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(53561/500000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(349559/500000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (4,5,7),true,(6711/20000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmmphStage0
