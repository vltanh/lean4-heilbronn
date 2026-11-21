module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmmppmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmppmmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((285637/1000000),(443099/1000000)), ((26037/200000),(201211/500000)), ((60777/125000),(867477/1000000)), ((997/1600),(907/1000)), ((60777/125000),(620241/1000000)), ((421269/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((36201/62500),(165181/200000)), ((212871/1000000),(12931/31250)), ((118297/500000),(35987/100000)), ((356401/500000),(850059/1000000)), ((813131/1000000),(1)), ((205239/1000000),(260109/500000))]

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
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(552740969059/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(719139817/1000000000)⟩, ⟨areaIndex (2,5,8),false,(309728444577/1000000000000)⟩,
   ⟨areaIndex (2,4,9),false,(64223/125000)⟩, ⟨areaIndex (2,4,5),false,(82396409379/125000000000)⟩, ⟨areaIndex (2,3,4),false,(64223/125000)⟩,
   ⟨areaIndex (1,5,9),false,(93753958033/100000000000)⟩, ⟨areaIndex (1,5,8),false,(68069986183/200000000000)⟩, ⟨areaIndex (0,5,9),false,(714363/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(25707781281/100000000000)⟩, ⟨areaIndex (0,4,5),false,(443077221483/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(714363/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(509997958763/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(845522447777/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(237066691109/500000000000)⟩,
   ⟨areaIndex (0,1,5),false,(143737693593/500000000000)⟩, ⟨areaIndex (0,1,3),false,(314891484111/500000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(109636498587/1000000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(1113373863/3906250000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(566828687/3906250000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(60777/125000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(4286306283/10000000000)⟩,
   ⟨areaIndex (1,4,5),true,(215077323339/500000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(377120690857/500000000000)⟩, ⟨areaIndex (1,3,4),true,(400016167/1000000000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(324796233509/1000000000000)⟩, ⟨areaIndex (0,5,8),true,(47252435383/500000000000)⟩,
   ⟨areaIndex (0,5,7),true,(14460091239/62500000000)⟩, ⟨areaIndex (0,4,9),true,(50625137669/125000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(334283494053/1000000000000)⟩, ⟨areaIndex (0,3,5),true,(399439/1000000)⟩, ⟨areaIndex (0,3,4),true,(269170579859/1000000000000)⟩,
   ⟨areaIndex (0,2,4),true,(60777/125000)⟩, ⟨areaIndex (0,2,3),true,(7027016647/15625000000)⟩, ⟨areaIndex (0,1,7),true,(6808144067/50000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(4119660941/12500000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (552740969059/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (719139817/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (309728444577/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (64223/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (82396409379/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (64223/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (93753958033/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (68069986183/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (714363/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (25707781281/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (443077221483/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (714363/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (509997958763/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (845522447777/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (237066691109/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (143737693593/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (314891484111/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,8,9) true true
      [((-1),[10, 13]), ((1),[10]), ((1),[4, 13]), ((1),[11, 12]), ((-1),[4, 11]), ((-1),[12])] (109636498587/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (1113373863/3906250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (566828687/3906250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (60777/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (4286306283/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (215077323339/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (377120690857/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (400016167/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (324796233509/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (47252435383/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (14460091239/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (50625137669/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (334283494053/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (399439/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (269170579859/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (60777/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (7027016647/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (6808144067/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (4119660941/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (4,5,9) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨7,0,1,4,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,0,1,3,5⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,0,1,3,7⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 4 3 5 8 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 7 1 3 5 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 9 2 3 4 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 4 0 1 7 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 5 8 0 1 3 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 5 8 2 3 4 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 7 9 0 1 3 5

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,2,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,2,7,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,4,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,3,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,3,4,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,4,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,5,7,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (3,5,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (4,5,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def terms32 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,2,3) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,3,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (2,3,5) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,3,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (4,5,7) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨7,0,1,5,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 0 8 2 3 4 5

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 3 5 0 2 4 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 5 8 0 1 7 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,3,5,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,5,7,9)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (1,2,3,7)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (2,3,5,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (2,4,5,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (2,3,5) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (2,4,5) 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (2,5,9) 7

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (3,5,7) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨2,0,3,7,8⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨5,0,2,3,7⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨5,0,3,7,9⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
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
   clause32_holds S hbox hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[50, 39, 31],⟨areaIndex (0,1,9),true,(161081/500000)⟩⟩, .regular ⟨.polynomial 0,[15, 40, 32],⟨areaIndex (0,1,7),false,(144067/500000)⟩⟩,
   .regular ⟨.polynomial 1,[46, 43, 22],⟨areaIndex (0,4,5),true,(35063/125000)⟩⟩, .regular ⟨.polynomial 2,[32, 30, 27],⟨areaIndex (2,3,4),true,(82777/250000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 33, 31],⟨areaIndex (3,4,7),false,(40973/125000)⟩⟩, .regular ⟨.polynomial 3,[8, 32, 31],⟨areaIndex (4,7,9),false,(40973/125000)⟩⟩,
   .regular ⟨.polynomial 4,[26, 25, 23],⟨areaIndex (4,5,9),true,(73909/250000)⟩⟩, .regular ⟨.polynomial 5,[60, 3, 55, 45, 20],⟨areaIndex (1,2,4),true,(196857/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[57, 35, 56, 37, 13],⟨areaIndex (0,2,7),true,(33883/200000)⟩⟩, .regular ⟨.polynomial 7,[39, 36, 38, 37, 14],⟨areaIndex (2,5,7),true,(21363/100000)⟩⟩,
   .regular ⟨.polynomial 8,[58, 30, 54, 38, 20],⟨areaIndex (2,4,8),true,(204109/1000000)⟩⟩, .regular ⟨.polynomial 9,[55, 4, 54, 31, 21],⟨areaIndex (4,8,9),true,(7353/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(7353/50000)⟩, ⟨areaIndex (2,4,8),true,(204109/1000000)⟩, ⟨areaIndex (2,5,7),true,(21363/100000)⟩,
   ⟨areaIndex (0,2,7),true,(33883/200000)⟩, ⟨areaIndex (1,2,4),true,(196857/1000000)⟩, ⟨areaIndex (4,5,9),true,(73909/250000)⟩,
   ⟨areaIndex (4,7,9),false,(40973/125000)⟩, ⟨areaIndex (3,4,7),false,(40973/125000)⟩, ⟨areaIndex (2,3,4),true,(82777/250000)⟩,
   ⟨areaIndex (0,4,5),true,(35063/125000)⟩, ⟨areaIndex (0,1,7),false,(144067/500000)⟩, ⟨areaIndex (0,1,9),true,(161081/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[4, 33, 45, 39, 16],⟨areaIndex (1,4,7),true,(145809/1000000)⟩⟩, .regular ⟨.polynomial 11,[10, 30, 53, 33, 13],⟨areaIndex (0,5,8),true,(101843/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[50, 31, 46, 36, 15],⟨areaIndex (1,5,8),true,(15297/100000)⟩⟩, .regular ⟨.polynomial 12,[51, 32, 47, 37, 22],⟨areaIndex (3,5,9),true,(323217/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[61, 47, 55, 3, 10],⟨areaIndex (0,1,7),true,(136213/1000000)⟩⟩, .regular ⟨.polynomial 13,[62, 48, 56, 4, 15],⟨areaIndex (4,7,9),true,(154957/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[17, 2, 58, 52, 24],⟨areaIndex (0,3,9),true,(5193/25000)⟩⟩, .regular ⟨.polynomial 15,[0, 50, 58, 53, 33],⟨areaIndex (3,7,9),true,(23867/250000)⟩⟩,
   .regular ⟨.polynomial 16,[42, 63, 37, 67, 4, 64, 30],⟨areaIndex (3,8,9),true,(209347/1000000)⟩⟩, .regular ⟨.polynomial 17,[57, 60, 5, 4, 55, 63, 27],⟨areaIndex (0,3,7),true,(190627/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[18, 61, 49, 3, 51, 65, 34],⟨areaIndex (3,4,7),true,(17211/100000)⟩⟩, .regular ⟨.polynomial 19,[54, 71, 62, 15, 22, 50, 26],⟨areaIndex (0,1,7),true,(181957/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(181957/1000000)⟩, ⟨areaIndex (3,4,7),true,(17211/100000)⟩, ⟨areaIndex (0,3,7),true,(190627/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(209347/1000000)⟩, ⟨areaIndex (3,7,9),true,(23867/250000)⟩, ⟨areaIndex (0,3,9),true,(5193/25000)⟩,
   ⟨areaIndex (4,7,9),true,(154957/1000000)⟩, ⟨areaIndex (0,1,7),true,(136213/1000000)⟩, ⟨areaIndex (3,5,9),true,(323217/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(15297/100000)⟩, ⟨areaIndex (0,5,8),true,(101843/1000000)⟩, ⟨areaIndex (1,4,7),true,(145809/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 20,[76, 41, 58, 10, 23, 46, 31],⟨areaIndex (0,3,9),true,(26157/100000)⟩⟩, .regular ⟨.polynomial 21,[21, 43, 52, 47, 54, 45, 20],⟨areaIndex (2,5,8),true,(29343/200000)⟩⟩,
   .regular ⟨.polynomial 22,[62, 65, 72, 57, 77, 6, 42],⟨areaIndex (5,7,9),true,(184461/1000000)⟩⟩, .regular ⟨.polynomial 23,[18, 5, 56],⟨areaIndex (0,2,3),true,(226521/500000)⟩⟩,
   .regular ⟨.polynomial 24,[19, 67, 54],⟨areaIndex (0,2,9),true,(71083/200000)⟩⟩, .regular ⟨.polynomial 25,[73, 15, 49],⟨areaIndex (0,4,5),true,(287843/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[65, 61, 10],⟨areaIndex (1,3,9),true,(70367/250000)⟩⟩, .regular ⟨.polynomial 27,[60, 58, 8],⟨areaIndex (2,3,4),true,(35811/100000)⟩⟩,
   .regular ⟨.polynomial 28,[59, 58, 14],⟨areaIndex (2,4,9),true,(340957/1000000)⟩⟩, .regular ⟨.polynomial 29,[23, 59, 6],⟨areaIndex (2,5,9),true,(491091/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[56, 13, 51],⟨areaIndex (3,5,9),true,(395347/1000000)⟩⟩, .regular ⟨.polynomial 31,[55, 23, 52],⟨areaIndex (4,5,9),true,(16653/50000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(16653/50000)⟩, ⟨areaIndex (3,5,9),true,(395347/1000000)⟩, ⟨areaIndex (2,5,9),true,(491091/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(340957/1000000)⟩, ⟨areaIndex (2,3,4),true,(35811/100000)⟩, ⟨areaIndex (1,3,9),true,(70367/250000)⟩,
   ⟨areaIndex (0,4,5),true,(287843/1000000)⟩, ⟨areaIndex (0,2,9),true,(71083/200000)⟩, ⟨areaIndex (0,2,3),true,(226521/500000)⟩,
   ⟨areaIndex (5,7,9),true,(184461/1000000)⟩, ⟨areaIndex (2,5,8),true,(29343/200000)⟩, ⟨areaIndex (0,3,9),true,(26157/100000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 32,[0],⟨areaIndex (2,5,9),false,(33347/50000)⟩⟩, .regular ⟨.polynomial 32,[3],⟨areaIndex (4,5,9),false,(508909/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[76],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 34,[9],⟨areaIndex (0,2,5),true,(287843/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[65],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 36,[9],⟨areaIndex (2,4,5),false,(64189/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,0,5, false⟩,[56, 73, 81, 18, 57, 50],⟨areaIndex (0,5,7),false,(49051/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[57, 74, 82, 19, 3, 4, 6],⟨areaIndex (2,5,7),false,(294119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[58, 75, 83, 20, 91, 81, 67],⟨areaIndex (3,4,7),true,(7511/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[59, 76, 84, 21, 91, 81, 10],⟨areaIndex (3,5,7),true,(93309/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,9, true⟩,[60, 77, 85, 22, 21, 15],⟨areaIndex (3,7,9),true,(21303/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[61, 78, 86, 23, 33, 32, 64],⟨areaIndex (5,7,8),true,(106497/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(106497/1000000)⟩, ⟨areaIndex (3,7,9),true,(21303/200000)⟩, ⟨areaIndex (3,5,7),true,(93309/200000)⟩,
   ⟨areaIndex (3,4,7),true,(7511/40000)⟩, ⟨areaIndex (2,5,7),false,(294119/1000000)⟩, ⟨areaIndex (0,5,7),false,(49051/100000)⟩,
   ⟨areaIndex (2,4,5),false,(64189/100000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(287843/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (4,5,9),false,(508909/1000000)⟩, ⟨areaIndex (2,5,9),false,(33347/50000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[60, 74, 87, 39, 18, 76, 12],⟨areaIndex (4,5,7),true,(339037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[59, 69, 35, 93, 40, 76, 39],⟨areaIndex (2,7,8),true,(67179/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[60, 70, 36, 94, 21, 17, 16],⟨areaIndex (2,8,9),true,(23469/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[61, 71, 37, 95, 29, 6, 5],⟨areaIndex (3,7,8),true,(123443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,7, true⟩,[62, 72, 38, 96, 97, 3],⟨areaIndex (4,7,8),true,(141327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[58, 8, 80, 82, 25, 101],⟨areaIndex (0,2,7),true,(34003/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[59, 9, 81, 83, 14, 100, 24],⟨areaIndex (0,5,7),true,(154021/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[60, 10, 82, 84, 16, 91, 88],⟨areaIndex (1,5,7),true,(392383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[61, 11, 83, 85, 15, 81],⟨areaIndex (3,5,7),false,(112363/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[62, 12, 84, 86, 20, 22, 21],⟨areaIndex (5,7,9),false,(146823/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[16, 78, 32, 47, 25, 22],⟨areaIndex (4,8,9),true,(77653/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 11, 7, 81, 95, 3],⟨areaIndex (1,5,8),true,(103963/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(103963/500000)⟩, ⟨areaIndex (4,8,9),true,(77653/500000)⟩, ⟨areaIndex (5,7,9),false,(146823/500000)⟩,
   ⟨areaIndex (3,5,7),false,(112363/200000)⟩, ⟨areaIndex (1,5,7),true,(392383/1000000)⟩, ⟨areaIndex (0,5,7),true,(154021/500000)⟩,
   ⟨areaIndex (0,2,7),true,(34003/200000)⟩, ⟨areaIndex (4,7,8),true,(141327/1000000)⟩, ⟨areaIndex (3,7,8),true,(123443/500000)⟩,
   ⟨areaIndex (2,8,9),true,(23469/62500)⟩, ⟨areaIndex (2,7,8),true,(67179/500000)⟩, ⟨areaIndex (4,5,7),true,(339037/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[3, 12, 8, 82, 28, 18, 87],⟨areaIndex (2,4,8),false,(165341/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[23, 78, 2, 81, 109, 21, 32],⟨areaIndex (0,2,8),true,(168221/500000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 40, 91],⟨areaIndex (0,2,3),true,(226821/500000)⟩⟩, .regular ⟨.polynomial 38,[98, 94, 16],⟨areaIndex (1,3,9),true,(58503/200000)⟩⟩,
   .regular ⟨.polynomial 39,[93, 54, 18],⟨areaIndex (2,3,5),true,(30927/40000)⟩⟩, .regular ⟨.polynomial 40,[94, 15, 13],⟨areaIndex (2,3,8),true,(118561/250000)⟩⟩,
   .regular ⟨.polynomial 41,[86, 13, 18],⟨areaIndex (4,5,7),true,(42603/125000)⟩⟩, .regular ⟨.polynomial 6,[4, 94, 115, 96, 72],⟨areaIndex (0,2,7),true,(170123/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 95, 97, 96, 24],⟨areaIndex (2,3,4),true,(398217/1000000)⟩⟩, .regular ⟨.polynomial 7,[4, 96, 98, 97, 74],⟨areaIndex (2,5,7),true,(113981/500000)⟩⟩,
   .regular ⟨.polynomial 42,[5, 22, 0, 92, 13],⟨areaIndex (2,5,8),true,(184297/1000000)⟩⟩, .regular ⟨.polynomial 43,[16, 102, 110, 15, 13],⟨areaIndex (0,1,7),true,(22183/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(22183/100000)⟩, ⟨areaIndex (2,5,8),true,(184297/1000000)⟩, ⟨areaIndex (2,5,7),true,(113981/500000)⟩,
   ⟨areaIndex (2,3,4),true,(398217/1000000)⟩, ⟨areaIndex (0,2,7),true,(170123/1000000)⟩, ⟨areaIndex (4,5,7),true,(42603/125000)⟩,
   ⟨areaIndex (2,3,8),true,(118561/250000)⟩, ⟨areaIndex (2,3,5),true,(30927/40000)⟩, ⟨areaIndex (1,3,9),true,(58503/200000)⟩,
   ⟨areaIndex (0,2,3),true,(226821/500000)⟩, ⟨areaIndex (0,2,8),true,(168221/500000)⟩, ⟨areaIndex (2,4,8),false,(165341/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 43,[17, 103, 111, 16, 70],⟨areaIndex (5,7,9),true,(226073/1000000)⟩⟩, .regular ⟨.polynomial 44,[108, 3, 17, 102, 16],⟨areaIndex (1,2,7),true,(3209/31250)⟩⟩,
   .regular ⟨.polynomial 45,[103, 7, 101, 28, 69],⟨areaIndex (2,5,7),true,(229069/1000000)⟩⟩, .regular ⟨.polynomial 45,[104, 8, 102, 29, 31],⟨areaIndex (3,4,7),true,(31911/125000)⟩⟩,
   .regular ⟨.polynomial 45,[32, 71, 103, 30, 9],⟨areaIndex (2,3,7),false,(155561/1000000)⟩⟩, .regular ⟨.polynomial 46,[104, 4, 103, 10, 33],⟨areaIndex (4,7,9),true,(44813/250000)⟩⟩,
   .regular ⟨.polynomial 47,[16, 98, 122, 7, 17],⟨areaIndex (0,5,8),true,(146451/1000000)⟩⟩, .regular ⟨.polynomial 48,[13, 96, 28, 101, 81],⟨areaIndex (3,8,9),true,(255147/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[69, 97, 29, 100, 82],⟨areaIndex (4,8,9),true,(43509/250000)⟩⟩, .regular ⟨.polynomial 17,[117, 120, 46, 9, 17, 26, 87],⟨areaIndex (0,3,7),true,(26447/100000)⟩⟩,
   .regular ⟨.polynomial 50,[13, 3, 107, 20, 17, 126, 40],⟨areaIndex (0,3,8),true,(125811/500000)⟩⟩, .regular ⟨.polynomial 51,[131, 105, 127, 18, 21, 108, 94],⟨areaIndex (2,4,8),true,(103877/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(103877/500000)⟩, ⟨areaIndex (0,3,8),true,(125811/500000)⟩, ⟨areaIndex (0,3,7),true,(26447/100000)⟩,
   ⟨areaIndex (4,8,9),true,(43509/250000)⟩, ⟨areaIndex (3,8,9),true,(255147/1000000)⟩, ⟨areaIndex (0,5,8),true,(146451/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(44813/250000)⟩, ⟨areaIndex (2,3,7),false,(155561/1000000)⟩, ⟨areaIndex (3,4,7),true,(31911/125000)⟩,
   ⟨areaIndex (2,5,7),true,(229069/1000000)⟩, ⟨areaIndex (1,2,7),true,(3209/31250)⟩, ⟨areaIndex (5,7,9),true,(226073/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 52,[12, 101, 115, 5, 123, 24, 98],⟨areaIndex (5,7,8),true,(113021/1000000)⟩⟩, .regular ⟨.polynomial 21,[16, 0, 112, 107, 114, 105, 80],⟨areaIndex (2,5,8),true,(190079/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[18, 4, 115],⟨areaIndex (0,2,3),true,(527593/1000000)⟩⟩, .regular ⟨.polynomial 24,[19, 126, 113],⟨areaIndex (0,2,9),true,(356123/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[5, 9, 110],⟨areaIndex (0,3,5),true,(491073/1000000)⟩⟩, .regular ⟨.polynomial 25,[133, 10, 109],⟨areaIndex (0,4,5),true,(332451/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[47, 129, 32],⟨areaIndex (0,5,9),false,(172789/250000)⟩⟩, .regular ⟨.polynomial 55,[17, 126, 120],⟨areaIndex (1,2,3),true,(18043/62500)⟩⟩,
   .regular ⟨.polynomial 27,[121, 119, 16],⟨areaIndex (2,3,4),true,(55161/125000)⟩⟩, .regular ⟨.polynomial 56,[122, 18, 47],⟨areaIndex (2,3,5),true,(394307/500000)⟩⟩,
   .regular ⟨.polynomial 57,[10, 8, 114],⟨areaIndex (2,4,5),true,(490833/1000000)⟩⟩, .regular ⟨.polynomial 28,[122, 121, 17],⟨areaIndex (2,4,9),true,(91313/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(91313/250000)⟩, ⟨areaIndex (2,4,5),true,(490833/1000000)⟩, ⟨areaIndex (2,3,5),true,(394307/500000)⟩,
   ⟨areaIndex (2,3,4),true,(55161/125000)⟩, ⟨areaIndex (1,2,3),true,(18043/62500)⟩, ⟨areaIndex (0,5,9),false,(172789/250000)⟩,
   ⟨areaIndex (0,4,5),true,(332451/1000000)⟩, ⟨areaIndex (0,3,5),true,(491073/1000000)⟩, ⟨areaIndex (0,2,9),true,(356123/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(527593/1000000)⟩, ⟨areaIndex (2,5,8),true,(190079/1000000)⟩, ⟨areaIndex (5,7,8),true,(113021/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 29,[21, 122, 23],⟨areaIndex (2,5,9),true,(274071/500000)⟩⟩, .regular ⟨.polynomial 30,[119, 17, 114],⟨areaIndex (3,5,9),true,(441147/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[118, 17, 115],⟨areaIndex (4,5,9),true,(90009/250000)⟩⟩, .regular ⟨.polynomial 32,[0],⟨areaIndex (2,5,9),false,(159991/250000)⟩⟩,
   .regular ⟨.polynomial 32,[3],⟨areaIndex (4,5,9),false,(225929/500000)⟩⟩, .regular ⟨.polynomial 33,[9],⟨areaIndex (1,2,5),true,(18043/62500)⟩⟩,
   .regular ⟨.polynomial 34,[12],⟨areaIndex (0,2,5),true,(332451/1000000)⟩⟩, .regular ⟨.polynomial 36,[10],⟨areaIndex (2,4,5),false,(69839/125000)⟩⟩,
   .regular ⟨.polynomial 36,[9],⟨areaIndex (2,3,4),false,(509167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[119, 136, 144, 33, 2, 3, 5],⟨areaIndex (2,5,7),false,(10683/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[120, 137, 145, 34, 27, 46, 123],⟨areaIndex (5,7,8),true,(63013/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[119, 133, 146, 39, 18, 13, 9],⟨areaIndex (3,5,7),true,(513613/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(513613/1000000)⟩, ⟨areaIndex (5,7,8),true,(63013/500000)⟩, ⟨areaIndex (2,5,7),false,(10683/40000)⟩,
   ⟨areaIndex (2,3,4),false,(509167/1000000)⟩, ⟨areaIndex (2,4,5),false,(69839/125000)⟩, ⟨areaIndex (0,2,5),true,(332451/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(18043/62500)⟩, ⟨areaIndex (4,5,9),false,(225929/500000)⟩, ⟨areaIndex (2,5,9),false,(159991/250000)⟩,
   ⟨areaIndex (4,5,9),true,(90009/250000)⟩, ⟨areaIndex (3,5,9),true,(441147/1000000)⟩, ⟨areaIndex (2,5,9),true,(274071/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[118, 128, 29, 152, 21, 15, 14],⟨areaIndex (2,3,8),true,(106461/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[119, 129, 30, 153, 6, 5],⟨areaIndex (2,5,8),false,(25439/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[120, 130, 31, 154, 42, 137, 35],⟨areaIndex (2,7,8),true,(34437/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[121, 131, 32, 155, 29, 35, 3],⟨areaIndex (3,7,8),true,(77859/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 36, 139, 141, 25, 160],⟨areaIndex (0,2,7),true,(185173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 37, 140, 142, 19, 18],⟨areaIndex (2,5,7),true,(58423/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 38, 141, 143, 73, 139],⟨areaIndex (3,5,7),false,(111737/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,8, false⟩,[10, 39, 142, 144, 5, 137, 135],⟨areaIndex (5,7,8),false,(1992/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[12, 136, 30, 32, 20, 17],⟨areaIndex (4,8,9),true,(7787/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, true⟩,[2, 10, 5, 139, 76, 40],⟨areaIndex (2,3,8),false,(577317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[3, 11, 6, 140, 25, 14, 145],⟨areaIndex (2,4,8),false,(224651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 12, 7, 141, 25, 5],⟨areaIndex (2,5,8),true,(216793/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(216793/1000000)⟩, ⟨areaIndex (2,4,8),false,(224651/1000000)⟩, ⟨areaIndex (2,3,8),false,(577317/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(7787/40000)⟩, ⟨areaIndex (5,7,8),false,(1992/15625)⟩, ⟨areaIndex (3,5,7),false,(111737/200000)⟩,
   ⟨areaIndex (2,5,7),true,(58423/250000)⟩, ⟨areaIndex (0,2,7),true,(185173/1000000)⟩, ⟨areaIndex (3,7,8),true,(77859/250000)⟩,
   ⟨areaIndex (2,7,8),true,(34437/250000)⟩, ⟨areaIndex (2,5,8),false,(25439/100000)⟩, ⟨areaIndex (2,3,8),true,(106461/200000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,7, true⟩,[5, 13, 8, 142, 149, 14],⟨areaIndex (2,7,8),false,(141393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[20, 138, 4, 141, 169, 18, 33],⟨areaIndex (0,2,8),true,(36897/100000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 40, 151],⟨areaIndex (0,2,3),true,(542643/1000000)⟩⟩, .regular ⟨.polynomial 58,[14, 3, 145],⟨areaIndex (2,3,5),true,(421049/500000)⟩⟩,
   .regular ⟨.polynomial 59,[40, 4, 144],⟨areaIndex (2,4,5),true,(517547/1000000)⟩⟩, .regular ⟨.polynomial 60,[11, 151, 52],⟨areaIndex (2,5,9),true,(110553/200000)⟩⟩,
   .regular ⟨.polynomial 61,[148, 14, 19],⟨areaIndex (3,5,7),true,(265231/500000)⟩⟩, .regular ⟨.polynomial 4,[147, 10, 144],⟨areaIndex (4,5,9),true,(15227/40000)⟩⟩,
   .regular ⟨.polynomial 62,[5, 17, 6, 157, 10],⟨areaIndex (0,2,7),true,(11807/62500)⟩⟩, .regular ⟨.polynomial 63,[0, 45, 7, 156, 8],⟨areaIndex (0,2,4),true,(260131/500000)⟩⟩,
   .regular ⟨.polynomial 7,[6, 157, 159, 5, 25],⟨areaIndex (2,5,7),true,(12417/50000)⟩⟩, .regular ⟨.polynomial 8,[1, 151, 175, 6, 12],⟨areaIndex (0,4,5),true,(429627/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(429627/1000000)⟩, ⟨areaIndex (2,5,7),true,(12417/50000)⟩, ⟨areaIndex (0,2,4),true,(260131/500000)⟩,
   ⟨areaIndex (0,2,7),true,(11807/62500)⟩, ⟨areaIndex (4,5,9),true,(15227/40000)⟩, ⟨areaIndex (3,5,7),true,(265231/500000)⟩,
   ⟨areaIndex (2,5,9),true,(110553/200000)⟩, ⟨areaIndex (2,4,5),true,(517547/1000000)⟩, ⟨areaIndex (2,3,5),true,(421049/500000)⟩,
   ⟨areaIndex (0,2,3),true,(542643/1000000)⟩, ⟨areaIndex (0,2,8),true,(36897/100000)⟩, ⟨areaIndex (2,7,8),false,(141393/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 8,[142, 13, 2, 152, 176],⟨areaIndex (2,4,5),false,(550037/1000000)⟩⟩, .regular ⟨.polynomial 64,[30, 158, 1, 9, 0],⟨areaIndex (0,3,5),true,(356981/500000)⟩⟩,
   .regular ⟨.polynomial 64,[145, 1, 2, 10, 31],⟨areaIndex (3,4,5),false,(93663/1000000)⟩⟩, .regular ⟨.polynomial 64,[146, 2, 32, 160, 11],⟨areaIndex (0,4,5),false,(429889/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[147, 3, 33, 161, 4],⟨areaIndex (2,3,5),false,(842611/1000000)⟩⟩, .regular ⟨.polynomial 65,[34, 10, 3, 6, 0],⟨areaIndex (0,5,7),true,(104929/250000)⟩⟩,
   .regular ⟨.polynomial 66,[35, 10, 6, 12, 5],⟨areaIndex (0,5,9),true,(661843/1000000)⟩⟩, .regular ⟨.polynomial 67,[5, 159, 148, 4, 3],⟨areaIndex (3,5,8),true,(98443/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[49, 25, 6, 67, 2],⟨areaIndex (3,5,9),false,(133859/250000)⟩⟩, .regular ⟨.polynomial 69,[7, 158, 2, 1, 0],⟨areaIndex (0,5,8),true,(245691/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[4, 159, 0, 69, 26],⟨areaIndex (0,5,9),true,(148371/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(148371/200000)⟩, ⟨areaIndex (0,5,8),true,(245691/1000000)⟩, ⟨areaIndex (3,5,9),false,(133859/250000)⟩,
   ⟨areaIndex (3,5,8),true,(98443/1000000)⟩, ⟨areaIndex (0,5,9),true,(661843/1000000)⟩, ⟨areaIndex (0,5,7),true,(104929/250000)⟩,
   ⟨areaIndex (2,3,5),false,(842611/1000000)⟩, ⟨areaIndex (0,4,5),false,(429889/1000000)⟩, ⟨areaIndex (3,4,5),false,(93663/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(356981/500000)⟩, ⟨areaIndex (2,4,5),false,(550037/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 52)
    (index := areaIndex (0,5,9)) (low := (148371/200000))
    (high := (172789/250000)) hb12
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmppmmStage1
