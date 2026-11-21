module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rpmpmmpLHLH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhlhStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((121539/1000000),(140267/400000)), ((52933/500000),(499167/1000000)), ((592493/1000000),(870993/1000000)), ((104009/250000),(42103/50000)), ((592493/1000000),(870993/1000000)), ((1545591/2000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((176969/500000),(174631/250000)), ((318669/1000000),(129693/200000)), ((845329/2000000),(20973/31250)), ((654577/1000000),(905167/1000000)), ((760969/1000000),(1)), ((121541/1000000),(840139/2000000))]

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
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true, Bracket.fact (3,5,8) false,
   Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(593434531683/1000000000000)⟩, ⟨areaIndex (3,4,5),false,(1075879054367/2000000000000)⟩, ⟨areaIndex (2,5,8),false,(50715642447/80000000000)⟩,
   ⟨areaIndex (2,4,5),false,(870993/1000000)⟩, ⟨areaIndex (2,3,4),false,(407507/1000000)⟩, ⟨areaIndex (1,5,9),false,(938605077687/1000000000000)⟩,
   ⟨areaIndex (1,3,4),false,(172919912357/250000000000)⟩, ⟨areaIndex (1,2,4),false,(765127/1000000)⟩, ⟨areaIndex (0,5,9),false,(878461/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(765133381773/1000000000000)⟩, ⟨areaIndex (0,3,8),false,(1318309145487/2000000000000)⟩, ⟨areaIndex (0,3,5),false,(878461/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(703973588979/1000000000000)⟩, ⟨areaIndex (0,2,8),false,(191025925227/250000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(924120945633/2000000000000)⟩, ⟨areaIndex (2,3,4),true,(129007/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(963858311557/2000000000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(22302315007/125000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(26383/62500)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(1313115819749/4000000000000)⟩, ⟨areaIndex (0,2,4),true,(592493/1000000)⟩, ⟨areaIndex (0,2,3),true,(296026411021/1000000000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(215601643147/2000000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(165010158953/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(76358109701/500000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (593434531683/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (1075879054367/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (50715642447/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (870993/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (407507/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (938605077687/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (172919912357/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (765127/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (878461/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (765133381773/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,8) true false
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (1318309145487/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (878461/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (703973588979/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (191025925227/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (924120945633/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (129007/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (963858311557/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (22302315007/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (26383/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (1313115819749/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (592493/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (296026411021/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (215601643147/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (165010158953/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (76358109701/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,2,3,4,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 3 1 2 7 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 3 1 4 5 7

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 4 2 5 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 7 8 2 3 4 5

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .affine (0,3,4,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,3,7,8)

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (1,2,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,5,7,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,5,7,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (4,5,7,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def terms17 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[(0,4,5),(4,5,7)]), ((-1023/1000),[(0,4,5)]), ((-1023/1000),[(0,5,7)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms20 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms21 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms22 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,3,4) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,3,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,2,4) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,2,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (1,3,4) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,5,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 5 0 3 7 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 5 7 2 3 4 9

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 7 9 2 3 4 5

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (0,3,5,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,4,7,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,3,5) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,4,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   clause17_holds S hbox hs,
   clause18_holds S hbox hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[45, 44, 16],⟨areaIndex (0,4,5),true,(182209/500000)⟩⟩, .regular ⟨.polynomial 1,[54, 47, 53, 48, 13],⟨areaIndex (0,2,7),true,(117379/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[30, 25, 29, 28, 4],⟨areaIndex (2,4,7),true,(115453/1000000)⟩⟩, .regular ⟨.polynomial 3,[56, 22, 52, 32, 7],⟨areaIndex (0,3,9),true,(13123/100000)⟩⟩,
   .regular ⟨.polynomial 4,[34, 23, 33, 26, 8],⟨areaIndex (3,5,9),true,(84561/500000)⟩⟩, .regular ⟨.polynomial 5,[63, 2, 57, 40, 12],⟨areaIndex (0,4,7),true,(19383/200000)⟩⟩,
   .regular ⟨.polynomial 6,[58, 22, 51, 34, 15],⟨areaIndex (2,4,8),true,(156369/1000000)⟩⟩, .regular ⟨.polynomial 7,[30, 66, 40, 60, 48, 54, 17],⟨areaIndex (1,2,7),true,(102677/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[44, 55, 25, 67, 43, 56, 20],⟨areaIndex (1,5,7),true,(179957/1000000)⟩⟩, .regular ⟨.polynomial 9,[35, 43, 32, 45, 34, 44, 16],⟨areaIndex (5,7,8),true,(103793/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[41, 0, 32, 33, 40, 25, 13],⟨areaIndex (3,7,8),true,(94499/1000000)⟩⟩, .regular ⟨.polynomial 11,[58, 5, 32],⟨areaIndex (0,3,4),true,(56583/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(56583/200000)⟩, ⟨areaIndex (3,7,8),true,(94499/1000000)⟩, ⟨areaIndex (5,7,8),true,(103793/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(179957/1000000)⟩, ⟨areaIndex (1,2,7),true,(102677/1000000)⟩, ⟨areaIndex (2,4,8),true,(156369/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(19383/200000)⟩, ⟨areaIndex (3,5,9),true,(84561/500000)⟩, ⟨areaIndex (0,3,9),true,(13123/100000)⟩,
   ⟨areaIndex (2,4,7),true,(115453/1000000)⟩, ⟨areaIndex (0,2,7),true,(117379/1000000)⟩, ⟨areaIndex (0,4,5),true,(182209/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[59, 55, 1],⟨areaIndex (0,3,8),true,(280499/1000000)⟩⟩, .regular ⟨.polynomial 13,[5, 48, 10],⟨areaIndex (1,2,4),true,(31113/100000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 46, 28],⟨areaIndex (1,5,9),true,(365957/1000000)⟩⟩, .regular ⟨.polynomial 15,[41, 38, 5],⟨areaIndex (2,5,8),true,(289793/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[32, 31, 6],⟨areaIndex (4,5,7),true,(289793/1000000)⟩⟩, .regular ⟨.polynomial 17,[45],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 18,[42],⟨areaIndex (4,5,9),false,(721/1000)⟩⟩, .support 19 ⟨areaIndex (0,4,5), areaIndex (4,5,7), areaIndex (0,5,7), (1023/1000)⟩ [18, 19] ⟨areaIndex (0,5,7),true,(153021/1000000)⟩,
   .support 20 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [6, 26] ⟨areaIndex (1,2,3),true,(50383/500000)⟩, .support 21 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [4, 22] ⟨areaIndex (3,5,7),true,(68703/500000)⟩,
   .regular ⟨.polynomial 22,[21],⟨areaIndex (0,2,5),true,(182209/500000)⟩⟩, .regular ⟨.polynomial 23,[45],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(182209/500000)⟩, ⟨areaIndex (3,5,7),true,(68703/500000)⟩,
   ⟨areaIndex (1,2,3),true,(50383/500000)⟩, ⟨areaIndex (0,5,7),true,(153021/1000000)⟩, ⟨areaIndex (4,5,9),false,(721/1000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (4,5,7),true,(289793/1000000)⟩, ⟨areaIndex (2,5,8),true,(289793/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(365957/1000000)⟩, ⟨areaIndex (1,2,4),true,(31113/100000)⟩, ⟨areaIndex (0,3,8),true,(280499/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[52],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[38, 48, 68, 23, 13, 56, 45],⟨areaIndex (3,4,7),true,(120497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[38, 0, 20, 73, 86, 5, 12],⟨areaIndex (1,2,7),true,(24577/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[38, 5, 7, 74, 81, 64, 12],⟨areaIndex (1,7,9),true,(121897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[39, 6, 8, 75, 81, 58],⟨areaIndex (2,3,7),true,(4761/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[40, 7, 9, 76, 79, 58, 53],⟨areaIndex (2,7,9),true,(112691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[39, 46, 74, 75, 86, 65, 21],⟨areaIndex (1,7,8),true,(103569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[40, 47, 75, 76, 8, 34],⟨areaIndex (2,5,8),false,(122993/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[41, 48, 76, 77, 28, 51, 27],⟨areaIndex (3,8,9),true,(106899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[41, 47, 75, 13, 21, 55, 52],⟨areaIndex (3,4,7),true,(33199/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[42, 48, 76, 14, 21, 52, 1],⟨areaIndex (3,7,8),true,(115271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[42, 32, 70, 8, 90, 86, 80],⟨areaIndex (0,7,8),true,(123831/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(123831/1000000)⟩, ⟨areaIndex (3,7,8),true,(115271/1000000)⟩, ⟨areaIndex (3,4,7),true,(33199/250000)⟩,
   ⟨areaIndex (3,8,9),true,(106899/1000000)⟩, ⟨areaIndex (2,5,8),false,(122993/200000)⟩, ⟨areaIndex (1,7,8),true,(103569/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(112691/1000000)⟩, ⟨areaIndex (2,3,7),true,(4761/50000)⟩, ⟨areaIndex (1,7,9),true,(121897/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(24577/200000)⟩, ⟨areaIndex (3,4,7),true,(120497/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[42, 2, 71, 74, 93, 84, 35],⟨areaIndex (0,5,7),true,(86873/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[42, 51, 9, 28, 76, 59, 56],⟨areaIndex (3,4,7),true,(27117/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 16, 64, 9, 98, 97, 95],⟨areaIndex (0,1,7),true,(50351/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[42, 55, 23, 32, 99, 97, 96],⟨areaIndex (0,1,8),true,(58479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 30, 63, 66, 68, 33],⟨areaIndex (2,4,7),true,(128599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 31, 64, 67, 70, 36, 8],⟨areaIndex (3,7,9),true,(106613/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[89, 36, 4],⟨areaIndex (0,3,4),true,(651/2000)⟩⟩, .regular ⟨.polynomial 26,[90, 7, 8],⟨areaIndex (0,3,8),true,(166051/500000)⟩⟩,
   .regular ⟨.polynomial 27,[17, 79, 3],⟨areaIndex (1,2,4),true,(86121/250000)⟩⟩, .regular ⟨.polynomial 28,[18, 14, 68],⟨areaIndex (1,2,8),true,(159727/500000)⟩⟩,
   .regular ⟨.polynomial 29,[84, 81, 8],⟨areaIndex (1,3,4),true,(64317/200000)⟩⟩, .regular ⟨.polynomial 30,[73, 17, 61],⟨areaIndex (2,5,9),true,(298691/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(298691/1000000)⟩, ⟨areaIndex (1,3,4),true,(64317/200000)⟩, ⟨areaIndex (1,2,8),true,(159727/500000)⟩,
   ⟨areaIndex (1,2,4),true,(86121/250000)⟩, ⟨areaIndex (0,3,8),true,(166051/500000)⟩, ⟨areaIndex (0,3,4),true,(651/2000)⟩,
   ⟨areaIndex (3,7,9),true,(106613/1000000)⟩, ⟨areaIndex (2,4,7),true,(128599/1000000)⟩, ⟨areaIndex (0,1,8),true,(58479/500000)⟩,
   ⟨areaIndex (0,1,7),true,(50351/500000)⟩, ⟨areaIndex (3,4,7),true,(27117/200000)⟩, ⟨areaIndex (0,5,7),true,(86873/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[3, 77, 88, 79, 30],⟨areaIndex (1,2,3),true,(4497/31250)⟩⟩, .regular ⟨.polynomial 32,[80, 1, 78, 77, 25],⟨areaIndex (2,4,9),true,(142961/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[103, 69, 7, 79, 25],⟨areaIndex (0,3,9),true,(37779/200000)⟩⟩, .regular ⟨.polynomial 33,[2, 70, 4, 80, 26],⟨areaIndex (1,3,9),true,(4421/31250)⟩⟩,
   .regular ⟨.polynomial 4,[82, 71, 81, 74, 27],⟨areaIndex (3,5,9),true,(28153/125000)⟩⟩, .regular ⟨.polynomial 5,[111, 12, 105, 88, 60],⟨areaIndex (0,4,7),true,(399/4000)⟩⟩,
   .regular ⟨.polynomial 34,[82, 73, 4, 76, 35],⟨areaIndex (2,3,4),true,(144837/1000000)⟩⟩, .regular ⟨.polynomial 8,[91, 102, 38, 114, 90, 103, 67],⟨areaIndex (1,5,7),true,(91149/500000)⟩⟩,
   .regular ⟨.polynomial 9,[82, 90, 79, 92, 40, 91, 63],⟨areaIndex (5,7,8),true,(21021/200000)⟩⟩, .regular ⟨.polynomial 35,[104, 9, 15, 34, 6, 83, 33],⟨areaIndex (0,7,9),true,(58389/500000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 72, 77, 84, 87, 41, 40],⟨areaIndex (3,5,7),true,(80179/500000)⟩⟩, .regular ⟨.polynomial 37,[4, 73, 81, 29, 87, 17, 35],⟨areaIndex (4,7,9),true,(164909/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(164909/1000000)⟩, ⟨areaIndex (3,5,7),true,(80179/500000)⟩, ⟨areaIndex (0,7,9),true,(58389/500000)⟩,
   ⟨areaIndex (5,7,8),true,(21021/200000)⟩, ⟨areaIndex (1,5,7),true,(91149/500000)⟩, ⟨areaIndex (2,3,4),true,(144837/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(399/4000)⟩, ⟨areaIndex (3,5,9),true,(28153/125000)⟩, ⟨areaIndex (1,3,9),true,(4421/31250)⟩,
   ⟨areaIndex (0,3,9),true,(37779/200000)⟩, ⟨areaIndex (2,4,9),true,(142961/1000000)⟩, ⟨areaIndex (1,2,3),true,(4497/31250)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 11,[107, 6, 22],⟨areaIndex (0,3,4),true,(65667/200000)⟩⟩, .regular ⟨.polynomial 38,[108, 24, 2],⟨areaIndex (0,3,5),true,(13347/31250)⟩⟩,
   .regular ⟨.polynomial 39,[97, 34, 2],⟨areaIndex (1,4,9),true,(189903/500000)⟩⟩, .regular ⟨.polynomial 15,[89, 86, 6],⟨areaIndex (2,5,8),true,(58221/200000)⟩⟩,
   .regular ⟨.polynomial 16,[80, 79, 7],⟨areaIndex (4,5,7),true,(58221/200000)⟩⟩, .regular ⟨.polynomial 18,[17],⟨areaIndex (4,5,9),false,(701309/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[11],⟨areaIndex (2,4,5),false,(855163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[79, 29, 13, 114, 121, 15, 4],⟨areaIndex (1,7,9),true,(137757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[79, 9, 31, 115, 118, 97, 20],⟨areaIndex (2,7,9),true,(4591/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[79, 34, 33, 116, 129, 20, 23],⟨areaIndex (1,2,7),true,(134513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[79, 86, 114, 115, 31, 105, 14],⟨areaIndex (1,7,8),true,(10479/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[80, 87, 115, 116, 48, 4],⟨areaIndex (2,5,8),false,(75373/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(75373/125000)⟩, ⟨areaIndex (1,7,8),true,(10479/100000)⟩, ⟨areaIndex (1,2,7),true,(134513/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(4591/40000)⟩, ⟨areaIndex (1,7,9),true,(137757/1000000)⟩, ⟨areaIndex (2,4,5),false,(855163/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(701309/1000000)⟩, ⟨areaIndex (4,5,7),true,(58221/200000)⟩, ⟨areaIndex (2,5,8),true,(58221/200000)⟩,
   ⟨areaIndex (1,4,9),true,(189903/500000)⟩, ⟨areaIndex (0,3,5),true,(13347/31250)⟩, ⟨areaIndex (0,3,4),true,(65667/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[81, 88, 116, 117, 21, 91, 19],⟨areaIndex (3,8,9),true,(120727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[81, 87, 15, 36, 12, 95, 92],⟨areaIndex (3,4,7),true,(1783/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[82, 88, 16, 37, 30, 92, 1],⟨areaIndex (3,7,8),true,(30949/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[81, 1, 110, 113, 132, 13, 74],⟨areaIndex (0,5,7),true,(34883/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[82, 2, 111, 114, 36, 32, 121],⟨areaIndex (0,7,8),true,(130089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[82, 91, 9, 21, 30, 99, 96],⟨areaIndex (3,4,7),true,(142947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[11, 13, 104, 37, 138, 136, 135],⟨areaIndex (0,1,7),true,(100831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[12, 95, 15, 72, 139, 137, 136],⟨areaIndex (0,1,8),true,(14689/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 23, 103, 106, 108, 73],⟨areaIndex (2,4,7),true,(65577/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 24, 104, 107, 110, 28, 8],⟨areaIndex (3,7,9),true,(117669/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[129, 28, 4],⟨areaIndex (0,3,4),true,(335697/1000000)⟩⟩, .regular ⟨.polynomial 40,[130, 7, 24],⟨areaIndex (0,3,5),true,(427773/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(427773/1000000)⟩, ⟨areaIndex (0,3,4),true,(335697/1000000)⟩, ⟨areaIndex (3,7,9),true,(117669/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(65577/500000)⟩, ⟨areaIndex (0,1,8),true,(14689/125000)⟩, ⟨areaIndex (0,1,7),true,(100831/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(142947/1000000)⟩, ⟨areaIndex (0,7,8),true,(130089/1000000)⟩, ⟨areaIndex (0,5,7),true,(34883/200000)⟩,
   ⟨areaIndex (3,7,8),true,(30949/250000)⟩, ⟨areaIndex (3,4,7),true,(1783/12500)⟩, ⟨areaIndex (3,8,9),true,(120727/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 26,[131, 7, 9],⟨areaIndex (0,3,8),true,(69377/200000)⟩⟩, .regular ⟨.polynomial 27,[15, 120, 4],⟨areaIndex (1,2,4),true,(358667/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 15, 109],⟨areaIndex (1,2,8),true,(332303/1000000)⟩⟩, .regular ⟨.polynomial 41,[122, 19, 27],⟨areaIndex (1,4,9),true,(197833/500000)⟩⟩,
   .regular ⟨.polynomial 30,[114, 19, 102],⟨areaIndex (2,5,9),true,(12031/40000)⟩⟩, .regular ⟨.polynomial 31,[3, 118, 129, 34, 71],⟨areaIndex (1,2,3),true,(6121/40000)⟩⟩,
   .regular ⟨.polynomial 32,[35, 1, 119, 118, 66],⟨areaIndex (2,4,9),true,(74969/500000)⟩⟩, .regular ⟨.polynomial 3,[144, 110, 8, 120, 66],⟨areaIndex (0,3,9),true,(95997/500000)⟩⟩,
   .regular ⟨.polynomial 5,[150, 11, 144, 127, 99],⟨areaIndex (0,4,7),true,(100301/1000000)⟩⟩, .regular ⟨.polynomial 34,[121, 112, 2, 115, 27],⟨areaIndex (2,3,4),true,(474/3125)⟩⟩,
   .regular ⟨.polynomial 42,[134, 113, 6, 123, 76],⟨areaIndex (1,3,9),true,(37129/250000)⟩⟩, .regular ⟨.polynomial 8,[131, 142, 30, 154, 130, 11, 107],⟨areaIndex (1,5,7),true,(5729/31250)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(5729/31250)⟩, ⟨areaIndex (1,3,9),true,(37129/250000)⟩, ⟨areaIndex (2,3,4),true,(474/3125)⟩,
   ⟨areaIndex (0,4,7),true,(100301/1000000)⟩, ⟨areaIndex (0,3,9),true,(95997/500000)⟩, ⟨areaIndex (2,4,9),true,(74969/500000)⟩,
   ⟨areaIndex (1,2,3),true,(6121/40000)⟩, ⟨areaIndex (2,5,9),true,(12031/40000)⟩, ⟨areaIndex (1,4,9),true,(197833/500000)⟩,
   ⟨areaIndex (1,2,8),true,(332303/1000000)⟩, ⟨areaIndex (1,2,4),true,(358667/1000000)⟩, ⟨areaIndex (0,3,8),true,(69377/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 9,[122, 130, 119, 132, 32, 131, 103],⟨areaIndex (5,7,8),true,(21053/200000)⟩⟩, .regular ⟨.polynomial 35,[144, 8, 15, 74, 5, 123, 73],⟨areaIndex (0,7,9),true,(61517/500000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 112, 117, 124, 127, 33, 80],⟨areaIndex (3,5,7),true,(40709/250000)⟩⟩, .regular ⟨.polynomial 37,[5, 113, 121, 30, 127, 17, 75],⟨areaIndex (4,7,9),true,(4431/25000)⟩⟩,
   .regular ⟨.polynomial 11,[147, 7, 22],⟨areaIndex (0,3,4),true,(42031/125000)⟩⟩, .regular ⟨.polynomial 39,[136, 33, 1],⟨areaIndex (1,4,9),true,(407997/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[128, 125, 5],⟨areaIndex (2,5,8),true,(58253/200000)⟩⟩, .regular ⟨.polynomial 16,[119, 118, 6],⟨areaIndex (4,5,7),true,(58253/200000)⟩⟩,
   .regular ⟨.polynomial 18,[15],⟨areaIndex (4,5,9),false,(27969/40000)⟩⟩, .regular ⟨.polynomial 24,[11],⟨areaIndex (2,4,5),false,(2651/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[118, 28, 13, 153, 160, 11, 4],⟨areaIndex (1,7,9),true,(142523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[118, 8, 31, 154, 157, 136, 18],⟨areaIndex (2,7,9),true,(28749/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(28749/250000)⟩, ⟨areaIndex (1,7,9),true,(142523/1000000)⟩, ⟨areaIndex (2,4,5),false,(2651/3125)⟩,
   ⟨areaIndex (4,5,9),false,(27969/40000)⟩, ⟨areaIndex (4,5,7),true,(58253/200000)⟩, ⟨areaIndex (2,5,8),true,(58253/200000)⟩,
   ⟨areaIndex (1,4,9),true,(407997/1000000)⟩, ⟨areaIndex (0,3,4),true,(42031/125000)⟩, ⟨areaIndex (4,7,9),true,(4431/25000)⟩,
   ⟨areaIndex (3,5,7),true,(40709/250000)⟩, ⟨areaIndex (0,7,9),true,(61517/500000)⟩, ⟨areaIndex (5,7,8),true,(21053/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[118, 33, 31, 155, 168, 18, 21],⟨areaIndex (1,2,7),true,(138609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[118, 125, 153, 154, 30, 144, 13],⟨areaIndex (1,7,8),true,(10493/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[119, 126, 154, 155, 87, 4],⟨areaIndex (2,5,8),false,(149451/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[120, 127, 155, 156, 19, 130, 58],⟨areaIndex (3,8,9),true,(121103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[120, 126, 14, 36, 11, 134, 131],⟨areaIndex (3,4,7),true,(72401/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[121, 127, 15, 37, 28, 131, 1],⟨areaIndex (3,7,8),true,(125457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[121, 33, 149, 5, 171, 91, 113],⟨areaIndex (0,5,7),true,(4379/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[121, 2, 150, 153, 35, 30, 160],⟨areaIndex (0,7,8),true,(132267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[10, 12, 142, 35, 176, 174, 173],⟨areaIndex (0,1,7),true,(50447/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[11, 133, 14, 110, 177, 175, 174],⟨areaIndex (0,1,8),true,(29431/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 21, 141, 144, 146, 111],⟨areaIndex (2,4,7),true,(132291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 22, 142, 145, 148, 66, 7],⟨areaIndex (3,7,9),true,(117941/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(117941/1000000)⟩, ⟨areaIndex (2,4,7),true,(132291/1000000)⟩, ⟨areaIndex (0,1,8),true,(29431/250000)⟩,
   ⟨areaIndex (0,1,7),true,(50447/500000)⟩, ⟨areaIndex (0,7,8),true,(132267/1000000)⟩, ⟨areaIndex (0,5,7),true,(4379/25000)⟩,
   ⟨areaIndex (3,7,8),true,(125457/1000000)⟩, ⟨areaIndex (3,4,7),true,(72401/500000)⟩, ⟨areaIndex (3,8,9),true,(121103/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(149451/250000)⟩, ⟨areaIndex (1,7,8),true,(10493/100000)⟩, ⟨areaIndex (1,2,7),true,(138609/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 25,[167, 27, 7],⟨areaIndex (0,3,4),true,(338103/1000000)⟩⟩, .regular ⟨.polynomial 40,[168, 6, 22],⟨areaIndex (0,3,5),true,(107749/250000)⟩⟩,
   .regular ⟨.polynomial 26,[169, 6, 8],⟨areaIndex (0,3,8),true,(87681/250000)⟩⟩, .regular ⟨.polynomial 27,[14, 158, 4],⟨areaIndex (1,2,4),true,(3639/10000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 14, 147],⟨areaIndex (1,2,8),true,(336539/1000000)⟩⟩, .regular ⟨.polynomial 29,[163, 160, 12],⟨areaIndex (1,3,4),true,(165401/500000)⟩⟩,
   .regular ⟨.polynomial 41,[161, 19, 26],⟨areaIndex (1,4,9),true,(412763/1000000)⟩⟩, .regular ⟨.polynomial 30,[153, 19, 141],⟨areaIndex (2,5,9),true,(75249/250000)⟩⟩,
   .regular ⟨.polynomial 31,[4, 157, 168, 34, 110],⟨areaIndex (1,2,3),true,(31339/200000)⟩⟩, .regular ⟨.polynomial 32,[35, 1, 158, 157, 105],⟨areaIndex (2,4,9),true,(152839/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[183, 149, 9, 159, 105],⟨areaIndex (0,3,9),true,(7709/40000)⟩⟩, .regular ⟨.polynomial 5,[189, 12, 183, 166, 138],⟨areaIndex (0,4,7),true,(50273/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(50273/500000)⟩, ⟨areaIndex (0,3,9),true,(7709/40000)⟩, ⟨areaIndex (2,4,9),true,(152839/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(31339/200000)⟩, ⟨areaIndex (2,5,9),true,(75249/250000)⟩, ⟨areaIndex (1,4,9),true,(412763/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(165401/500000)⟩, ⟨areaIndex (1,2,8),true,(336539/1000000)⟩, ⟨areaIndex (1,2,4),true,(3639/10000)⟩,
   ⟨areaIndex (0,3,8),true,(87681/250000)⟩, ⟨areaIndex (0,3,5),true,(107749/250000)⟩, ⟨areaIndex (0,3,4),true,(338103/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 34,[160, 151, 2, 154, 27],⟨areaIndex (2,3,4),true,(153289/1000000)⟩⟩, .regular ⟨.polynomial 42,[173, 152, 6, 162, 115],⟨areaIndex (1,3,9),true,(9607/62500)⟩⟩,
   .regular ⟨.polynomial 8,[170, 181, 30, 193, 169, 12, 146],⟨areaIndex (1,5,7),true,(183789/1000000)⟩⟩, .regular ⟨.polynomial 9,[161, 169, 158, 171, 32, 170, 142],⟨areaIndex (5,7,8),true,(26321/250000)⟩⟩,
   .regular ⟨.polynomial 35,[183, 8, 16, 113, 5, 162, 112],⟨areaIndex (0,7,9),true,(24659/200000)⟩⟩, .regular ⟨.polynomial 36,[4, 151, 156, 163, 166, 33, 119],⟨areaIndex (3,5,7),true,(81687/500000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 152, 160, 30, 166, 18, 114],⟨areaIndex (4,7,9),true,(35559/200000)⟩⟩, .regular ⟨.polynomial 11,[186, 7, 26],⟨areaIndex (0,3,4),true,(84587/250000)⟩⟩,
   .regular ⟨.polynomial 39,[175, 33, 1],⟨areaIndex (1,4,9),true,(206659/500000)⟩⟩, .regular ⟨.polynomial 15,[167, 164, 5],⟨areaIndex (2,5,8),true,(72821/250000)⟩⟩,
   .regular ⟨.polynomial 16,[158, 157, 6],⟨areaIndex (4,5,7),true,(72821/250000)⟩⟩, .regular ⟨.polynomial 18,[15],⟨areaIndex (4,5,9),false,(174751/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(174751/250000)⟩, ⟨areaIndex (4,5,7),true,(72821/250000)⟩, ⟨areaIndex (2,5,8),true,(72821/250000)⟩,
   ⟨areaIndex (1,4,9),true,(206659/500000)⟩, ⟨areaIndex (0,3,4),true,(84587/250000)⟩, ⟨areaIndex (4,7,9),true,(35559/200000)⟩,
   ⟨areaIndex (3,5,7),true,(81687/500000)⟩, ⟨areaIndex (0,7,9),true,(24659/200000)⟩, ⟨areaIndex (5,7,8),true,(26321/250000)⟩,
   ⟨areaIndex (1,5,7),true,(183789/1000000)⟩, ⟨areaIndex (1,3,9),true,(9607/62500)⟩, ⟨areaIndex (2,3,4),true,(153289/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 24,[11],⟨areaIndex (2,4,5),false,(846711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[157, 32, 13, 192, 199, 11, 4],⟨areaIndex (1,7,9),true,(143987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[157, 8, 31, 193, 196, 175, 18],⟨areaIndex (2,7,9),true,(115019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[157, 33, 31, 194, 207, 18, 22],⟨areaIndex (1,2,7),true,(70071/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[157, 164, 192, 193, 31, 183, 13],⟨areaIndex (1,7,8),true,(52497/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[158, 165, 193, 194, 126, 4],⟨areaIndex (2,5,8),false,(298293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[159, 166, 194, 195, 19, 169, 97],⟨areaIndex (3,8,9),true,(15149/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[159, 165, 14, 36, 11, 173, 170],⟨areaIndex (3,4,7),true,(145079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[160, 166, 15, 37, 29, 170, 1],⟨areaIndex (3,7,8),true,(25181/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[160, 34, 188, 5, 210, 130, 152],⟨areaIndex (0,5,7),true,(175703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[160, 2, 189, 192, 36, 31, 199],⟨areaIndex (0,7,8),true,(66419/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[160, 169, 9, 20, 29, 177, 174],⟨areaIndex (3,4,7),true,(29019/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(29019/200000)⟩, ⟨areaIndex (0,7,8),true,(66419/500000)⟩, ⟨areaIndex (0,5,7),true,(175703/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(25181/200000)⟩, ⟨areaIndex (3,4,7),true,(145079/1000000)⟩, ⟨areaIndex (3,8,9),true,(15149/125000)⟩,
   ⟨areaIndex (2,5,8),false,(298293/500000)⟩, ⟨areaIndex (1,7,8),true,(52497/500000)⟩, ⟨areaIndex (1,2,7),true,(70071/500000)⟩,
   ⟨areaIndex (2,7,9),true,(115019/1000000)⟩, ⟨areaIndex (1,7,9),true,(143987/1000000)⟩, ⟨areaIndex (2,4,5),false,(846711/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[11, 13, 182, 37, 216, 214, 213],⟨areaIndex (0,1,7),true,(100909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[12, 173, 15, 150, 217, 215, 214],⟨areaIndex (0,1,8),true,(29443/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 22, 181, 184, 186, 151],⟨areaIndex (2,4,7),true,(132561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 23, 182, 185, 188, 106, 8],⟨areaIndex (3,7,9),true,(59003/500000)⟩⟩,
   .regular ⟨.polynomial 25,[207, 28, 4],⟨areaIndex (0,3,4),true,(338641/1000000)⟩⟩, .regular ⟨.polynomial 40,[208, 7, 23],⟨areaIndex (0,3,5),true,(432077/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[209, 7, 9],⟨areaIndex (0,3,8),true,(351743/1000000)⟩⟩, .regular ⟨.polynomial 27,[15, 198, 4],⟨areaIndex (1,2,4),true,(365703/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 15, 187],⟨areaIndex (1,2,8),true,(42267/125000)⟩⟩, .regular ⟨.polynomial 29,[203, 200, 9],⟨areaIndex (1,3,4),true,(66219/200000)⟩⟩,
   .regular ⟨.polynomial 41,[201, 20, 27],⟨areaIndex (1,4,9),true,(207391/500000)⟩⟩, .regular ⟨.polynomial 30,[193, 20, 181],⟨areaIndex (2,5,9),true,(301019/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(301019/1000000)⟩, ⟨areaIndex (1,4,9),true,(207391/500000)⟩, ⟨areaIndex (1,3,4),true,(66219/200000)⟩,
   ⟨areaIndex (1,2,8),true,(42267/125000)⟩, ⟨areaIndex (1,2,4),true,(365703/1000000)⟩, ⟨areaIndex (0,3,8),true,(351743/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(432077/1000000)⟩, ⟨areaIndex (0,3,4),true,(338641/1000000)⟩, ⟨areaIndex (3,7,9),true,(59003/500000)⟩,
   ⟨areaIndex (2,4,7),true,(132561/1000000)⟩, ⟨areaIndex (0,1,8),true,(29443/250000)⟩, ⟨areaIndex (0,1,7),true,(100909/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 31,[4, 197, 208, 35, 150],⟨areaIndex (1,2,3),true,(39433/250000)⟩⟩, .regular ⟨.polynomial 32,[36, 1, 198, 197, 145],⟨areaIndex (2,4,9),true,(30703/200000)⟩⟩,
   .regular ⟨.polynomial 3,[223, 189, 9, 199, 145],⟨areaIndex (0,3,9),true,(192889/1000000)⟩⟩, .regular ⟨.polynomial 5,[229, 12, 223, 206, 178],⟨areaIndex (0,4,7),true,(20121/200000)⟩⟩,
   .regular ⟨.polynomial 34,[200, 191, 2, 194, 28],⟨areaIndex (2,3,4),true,(19201/125000)⟩⟩, .regular ⟨.polynomial 42,[213, 192, 6, 202, 155],⟨areaIndex (1,3,9),true,(6173/40000)⟩⟩,
   .regular ⟨.polynomial 8,[210, 221, 31, 233, 209, 12, 186],⟨areaIndex (1,5,7),true,(2874/15625)⟩⟩, .regular ⟨.polynomial 9,[201, 209, 198, 211, 33, 210, 182],⟨areaIndex (5,7,8),true,(52643/500000)⟩⟩,
   .regular ⟨.polynomial 35,[223, 8, 16, 153, 5, 202, 152],⟨areaIndex (0,7,9),true,(15419/125000)⟩⟩, .regular ⟨.polynomial 36,[4, 191, 196, 203, 206, 34, 159],⟨areaIndex (3,5,7),true,(40869/250000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 192, 200, 31, 206, 18, 154],⟨areaIndex (4,7,9),true,(44477/250000)⟩⟩, .regular ⟨.polynomial 11,[226, 7, 23],⟨areaIndex (0,3,4),true,(3387/10000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(3387/10000)⟩, ⟨areaIndex (4,7,9),true,(44477/250000)⟩, ⟨areaIndex (3,5,7),true,(40869/250000)⟩,
   ⟨areaIndex (0,7,9),true,(15419/125000)⟩, ⟨areaIndex (5,7,8),true,(52643/500000)⟩, ⟨areaIndex (1,5,7),true,(2874/15625)⟩,
   ⟨areaIndex (1,3,9),true,(6173/40000)⟩, ⟨areaIndex (2,3,4),true,(19201/125000)⟩, ⟨areaIndex (0,4,7),true,(20121/200000)⟩,
   ⟨areaIndex (0,3,9),true,(192889/1000000)⟩, ⟨areaIndex (2,4,9),true,(30703/200000)⟩, ⟨areaIndex (1,2,3),true,(39433/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 39,[215, 34, 1],⟨areaIndex (1,4,9),true,(82979/200000)⟩⟩, .regular ⟨.polynomial 15,[207, 204, 5],⟨areaIndex (2,5,8),true,(145643/500000)⟩⟩,
   .regular ⟨.polynomial 16,[198, 197, 6],⟨areaIndex (4,5,7),true,(145643/500000)⟩⟩, .regular ⟨.polynomial 18,[15],⟨areaIndex (4,5,9),false,(698981/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[11],⟨areaIndex (2,4,5),false,(105799/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[197, 29, 13, 232, 239, 11, 4],⟨areaIndex (1,7,9),true,(4509/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[197, 8, 32, 233, 236, 215, 18],⟨areaIndex (2,7,9),true,(57511/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[197, 34, 32, 234, 247, 18, 22],⟨areaIndex (1,2,7),true,(140631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[197, 204, 232, 233, 31, 223, 13],⟨areaIndex (1,7,8),true,(52507/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[198, 205, 233, 234, 166, 4],⟨areaIndex (2,5,8),false,(119269/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[199, 206, 234, 235, 19, 209, 137],⟨areaIndex (3,8,9),true,(30303/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[199, 205, 14, 37, 11, 213, 210],⟨areaIndex (3,4,7),true,(145129/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(145129/1000000)⟩, ⟨areaIndex (3,8,9),true,(30303/250000)⟩, ⟨areaIndex (2,5,8),false,(119269/200000)⟩,
   ⟨areaIndex (1,7,8),true,(52507/500000)⟩, ⟨areaIndex (1,2,7),true,(140631/1000000)⟩, ⟨areaIndex (2,7,9),true,(57511/500000)⟩,
   ⟨areaIndex (1,7,9),true,(4509/31250)⟩, ⟨areaIndex (2,4,5),false,(105799/125000)⟩, ⟨areaIndex (4,5,9),false,(698981/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(145643/500000)⟩, ⟨areaIndex (2,5,8),true,(145643/500000)⟩, ⟨areaIndex (1,4,9),true,(82979/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[200, 206, 15, 38, 29, 210, 1],⟨areaIndex (3,7,8),true,(25207/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[200, 34, 228, 5, 250, 170, 192],⟨areaIndex (0,5,7),true,(175877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[200, 2, 229, 232, 36, 31, 239],⟨areaIndex (0,7,8),true,(132987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[200, 209, 9, 20, 29, 217, 214],⟨areaIndex (3,4,7),true,(4537/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[11, 13, 222, 37, 256, 254, 253],⟨areaIndex (0,1,7),true,(6307/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[12, 213, 15, 190, 257, 255, 254],⟨areaIndex (0,1,8),true,(58891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 22, 221, 224, 226, 191],⟨areaIndex (2,4,7),true,(26523/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 23, 222, 225, 228, 146, 8],⟨areaIndex (3,7,9),true,(118019/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[247, 28, 4],⟨areaIndex (0,3,4),true,(338789/1000000)⟩⟩, .regular ⟨.polynomial 40,[248, 7, 23],⟨areaIndex (0,3,5),true,(432353/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[249, 7, 9],⟨areaIndex (0,3,8),true,(176011/500000)⟩⟩, .regular ⟨.polynomial 27,[15, 238, 4],⟨areaIndex (1,2,4),true,(183123/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(183123/500000)⟩, ⟨areaIndex (0,3,8),true,(176011/500000)⟩, ⟨areaIndex (0,3,5),true,(432353/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(338789/1000000)⟩, ⟨areaIndex (3,7,9),true,(118019/1000000)⟩, ⟨areaIndex (2,4,7),true,(26523/200000)⟩,
   ⟨areaIndex (0,1,8),true,(58891/500000)⟩, ⟨areaIndex (0,1,7),true,(6307/62500)⟩, ⟨areaIndex (3,4,7),true,(4537/31250)⟩,
   ⟨areaIndex (0,7,8),true,(132987/1000000)⟩, ⟨areaIndex (0,5,7),true,(175877/1000000)⟩, ⟨areaIndex (3,7,8),true,(25207/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 28,[16, 15, 227],⟨areaIndex (1,2,8),true,(67729/200000)⟩⟩, .regular ⟨.polynomial 29,[243, 240, 9],⟨areaIndex (1,3,4),true,(20699/62500)⟩⟩,
   .regular ⟨.polynomial 41,[241, 20, 27],⟨areaIndex (1,4,9),true,(103799/250000)⟩⟩, .regular ⟨.polynomial 30,[233, 20, 221],⟨areaIndex (2,5,9),true,(150511/500000)⟩⟩,
   .regular ⟨.polynomial 31,[4, 237, 248, 35, 190],⟨areaIndex (1,2,3),true,(78997/500000)⟩⟩, .regular ⟨.polynomial 32,[36, 1, 238, 237, 185],⟨areaIndex (2,4,9),true,(153649/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[263, 229, 9, 239, 185],⟨areaIndex (0,3,9),true,(96467/500000)⟩⟩, .regular ⟨.polynomial 5,[269, 12, 263, 246, 218],⟨areaIndex (0,4,7),true,(12577/125000)⟩⟩,
   .regular ⟨.polynomial 34,[240, 231, 2, 234, 28],⟨areaIndex (2,3,4),true,(76833/500000)⟩⟩, .regular ⟨.polynomial 42,[253, 232, 6, 242, 195],⟨areaIndex (1,3,9),true,(154451/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[250, 261, 31, 273, 249, 12, 226],⟨areaIndex (1,5,7),true,(183973/1000000)⟩⟩, .regular ⟨.polynomial 9,[241, 249, 238, 251, 33, 250, 222],⟨areaIndex (5,7,8),true,(105287/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(105287/1000000)⟩, ⟨areaIndex (1,5,7),true,(183973/1000000)⟩, ⟨areaIndex (1,3,9),true,(154451/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(76833/500000)⟩, ⟨areaIndex (0,4,7),true,(12577/125000)⟩, ⟨areaIndex (0,3,9),true,(96467/500000)⟩,
   ⟨areaIndex (2,4,9),true,(153649/1000000)⟩, ⟨areaIndex (1,2,3),true,(78997/500000)⟩, ⟨areaIndex (2,5,9),true,(150511/500000)⟩,
   ⟨areaIndex (1,4,9),true,(103799/250000)⟩, ⟨areaIndex (1,3,4),true,(20699/62500)⟩, ⟨areaIndex (1,2,8),true,(67729/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 35,[263, 8, 16, 193, 5, 242, 192],⟨areaIndex (0,7,9),true,(30841/250000)⟩⟩, .regular ⟨.polynomial 36,[4, 231, 236, 243, 246, 34, 199],⟨areaIndex (3,5,7),true,(32699/200000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 232, 240, 31, 246, 18, 194],⟨areaIndex (4,7,9),true,(177929/1000000)⟩⟩, .regular ⟨.polynomial 39,[254, 33, 0],⟨areaIndex (1,4,9),true,(415217/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[246, 243, 4],⟨areaIndex (2,5,8),true,(291287/1000000)⟩⟩, .regular ⟨.polynomial 16,[237, 236, 5],⟨areaIndex (4,5,7),true,(291287/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[14],⟨areaIndex (4,5,9),false,(349489/500000)⟩⟩, .regular ⟨.polynomial 24,[10],⟨areaIndex (2,4,5),false,(423167/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[236, 28, 12, 271, 278, 10, 4],⟨areaIndex (1,7,9),true,(2887/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[235, 32, 30, 272, 285, 16, 20],⟨areaIndex (1,2,7),true,(14077/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[235, 242, 270, 271, 29, 261, 11],⟨areaIndex (1,7,8),true,(105019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[236, 243, 271, 272, 204, 3],⟨areaIndex (2,5,8),false,(596301/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(596301/1000000)⟩, ⟨areaIndex (1,7,8),true,(105019/1000000)⟩, ⟨areaIndex (1,2,7),true,(14077/100000)⟩,
   ⟨areaIndex (1,7,9),true,(2887/20000)⟩, ⟨areaIndex (2,4,5),false,(423167/500000)⟩, ⟨areaIndex (4,5,9),false,(349489/500000)⟩,
   ⟨areaIndex (4,5,7),true,(291287/1000000)⟩, ⟨areaIndex (2,5,8),true,(291287/1000000)⟩, ⟨areaIndex (1,4,9),true,(415217/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(177929/1000000)⟩, ⟨areaIndex (3,5,7),true,(32699/200000)⟩, ⟨areaIndex (0,7,9),true,(30841/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[237, 244, 272, 273, 17, 247, 175],⟨areaIndex (3,8,9),true,(60609/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[237, 243, 12, 35, 26, 247, 0],⟨areaIndex (3,7,8),true,(126071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[237, 31, 265, 4, 287, 207, 229],⟨areaIndex (0,5,7),true,(87963/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[237, 35, 266, 269, 33, 28, 276],⟨areaIndex (0,7,8),true,(33257/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[237, 246, 7, 17, 26, 254, 251],⟨areaIndex (3,4,7),true,(29041/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[9, 249, 12, 226, 293, 291, 290],⟨areaIndex (0,1,8),true,(14723/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 18, 257, 260, 262, 227],⟨areaIndex (2,4,7),true,(8289/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[7, 19, 258, 261, 264, 182, 6],⟨areaIndex (3,7,9),true,(59011/500000)⟩⟩,
   .regular ⟨.polynomial 25,[283, 24, 3],⟨areaIndex (0,3,4),true,(338821/1000000)⟩⟩, .regular ⟨.polynomial 40,[284, 6, 19],⟨areaIndex (0,3,5),true,(432421/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[285, 6, 8],⟨areaIndex (0,3,8),true,(352099/1000000)⟩⟩, .regular ⟨.polynomial 27,[13, 274, 4],⟨areaIndex (1,2,4),true,(183197/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(183197/500000)⟩, ⟨areaIndex (0,3,8),true,(352099/1000000)⟩, ⟨areaIndex (0,3,5),true,(432421/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(338821/1000000)⟩, ⟨areaIndex (3,7,9),true,(59011/500000)⟩, ⟨areaIndex (2,4,7),true,(8289/62500)⟩,
   ⟨areaIndex (0,1,8),true,(14723/125000)⟩, ⟨areaIndex (3,4,7),true,(29041/200000)⟩, ⟨areaIndex (0,7,8),true,(33257/250000)⟩,
   ⟨areaIndex (0,5,7),true,(87963/500000)⟩, ⟨areaIndex (3,7,8),true,(126071/1000000)⟩, ⟨areaIndex (3,8,9),true,(60609/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 28,[14, 13, 263],⟨areaIndex (1,2,8),true,(338789/1000000)⟩⟩, .regular ⟨.polynomial 29,[279, 276, 8],⟨areaIndex (1,3,4),true,(66241/200000)⟩⟩,
   .regular ⟨.polynomial 41,[277, 17, 23],⟨areaIndex (1,4,9),true,(415279/1000000)⟩⟩, .regular ⟨.polynomial 31,[3, 272, 283, 30, 225],⟨areaIndex (1,2,3),true,(158057/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[31, 36, 273, 272, 220],⟨areaIndex (2,4,9),true,(153673/1000000)⟩⟩, .regular ⟨.polynomial 3,[298, 264, 8, 274, 220],⟨areaIndex (0,3,9),true,(192943/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[304, 11, 298, 281, 253],⟨areaIndex (0,4,7),true,(50309/500000)⟩⟩, .regular ⟨.polynomial 34,[275, 266, 2, 269, 24],⟨areaIndex (2,3,4),true,(38419/250000)⟩⟩,
   .regular ⟨.polynomial 42,[288, 267, 5, 277, 230],⟨areaIndex (1,3,9),true,(38619/250000)⟩⟩, .regular ⟨.polynomial 8,[285, 296, 27, 308, 284, 11, 261],⟨areaIndex (1,5,7),true,(91991/500000)⟩⟩,
   .regular ⟨.polynomial 35,[297, 42, 14, 227, 4, 276, 226],⟨areaIndex (0,7,9),true,(123367/1000000)⟩⟩, .regular ⟨.polynomial 37,[3, 265, 273, 64, 279, 15, 227],⟨areaIndex (4,7,9),true,(177933/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(177933/1000000)⟩, ⟨areaIndex (0,7,9),true,(123367/1000000)⟩, ⟨areaIndex (1,5,7),true,(91991/500000)⟩,
   ⟨areaIndex (1,3,9),true,(38619/250000)⟩, ⟨areaIndex (2,3,4),true,(38419/250000)⟩, ⟨areaIndex (0,4,7),true,(50309/500000)⟩,
   ⟨areaIndex (0,3,9),true,(192943/1000000)⟩, ⟨areaIndex (2,4,9),true,(153673/1000000)⟩, ⟨areaIndex (1,2,3),true,(158057/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(415279/1000000)⟩, ⟨areaIndex (1,3,4),true,(66241/200000)⟩, ⟨areaIndex (1,2,8),true,(338789/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 39,[287, 27, 0],⟨areaIndex (1,4,9),true,(415283/1000000)⟩⟩, .regular ⟨.polynomial 24,[5],⟨areaIndex (2,4,5),false,(211581/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[266, 21, 7, 301, 308, 5, 1],⟨areaIndex (1,7,9),true,(72181/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[265, 25, 23, 302, 315, 11, 14],⟨areaIndex (1,2,7),true,(140807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[265, 272, 300, 301, 59, 291, 6],⟨areaIndex (1,7,8),true,(5251/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[266, 273, 301, 302, 234, 3],⟨areaIndex (2,5,8),false,(596293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[267, 274, 302, 303, 12, 277, 205],⟨areaIndex (3,8,9),true,(121219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[267, 273, 8, 28, 20, 277, 0],⟨areaIndex (3,7,8),true,(126081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[267, 25, 295, 4, 317, 237, 259],⟨areaIndex (0,5,7),true,(175939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[267, 28, 296, 299, 27, 22, 306],⟨areaIndex (0,7,8),true,(1663/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[267, 276, 7, 12, 20, 284, 281],⟨areaIndex (3,4,7),true,(145209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 47, 286, 289, 291, 256],⟨areaIndex (2,4,7),true,(66313/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(66313/500000)⟩, ⟨areaIndex (3,4,7),true,(145209/1000000)⟩, ⟨areaIndex (0,7,8),true,(1663/12500)⟩,
   ⟨areaIndex (0,5,7),true,(175939/1000000)⟩, ⟨areaIndex (3,7,8),true,(126081/1000000)⟩, ⟨areaIndex (3,8,9),true,(121219/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(596293/1000000)⟩, ⟨areaIndex (1,7,8),true,(5251/50000)⟩, ⟨areaIndex (1,2,7),true,(140807/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(72181/500000)⟩, ⟨areaIndex (2,4,5),false,(211581/250000)⟩, ⟨areaIndex (1,4,9),true,(415283/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 48, 287, 290, 293, 211, 5],⟨areaIndex (3,7,9),true,(118023/1000000)⟩⟩, .regular ⟨.polynomial 25,[312, 18, 2],⟨areaIndex (0,3,4),true,(338827/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[313, 4, 6],⟨areaIndex (0,3,8),true,(352121/1000000)⟩⟩, .regular ⟨.polynomial 27,[11, 302, 3],⟨areaIndex (1,2,4),true,(366433/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 11, 291],⟨areaIndex (1,2,8),true,(338827/1000000)⟩⟩, .regular ⟨.polynomial 31,[1, 298, 309, 21, 251],⟨areaIndex (1,2,3),true,(19759/125000)⟩⟩,
   .regular ⟨.polynomial 32,[22, 62, 299, 298, 246],⟨areaIndex (2,4,9),true,(76839/500000)⟩⟩, .regular ⟨.polynomial 3,[324, 290, 5, 300, 246],⟨areaIndex (0,3,9),true,(38589/200000)⟩⟩,
   .regular ⟨.polynomial 34,[300, 291, 1, 294, 49],⟨areaIndex (2,3,4),true,(76839/500000)⟩⟩, .regular ⟨.polynomial 35,[320, 65, 8, 250, 1, 299, 249],⟨areaIndex (0,7,9),true,(15421/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[284, 14, 12, 321, 334, 4, 5],⟨areaIndex (1,2,7),true,(140817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[283, 289, 1, 14, 8, 293, 16],⟨areaIndex (3,7,8),true,(31521/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(31521/250000)⟩, ⟨areaIndex (1,2,7),true,(140817/1000000)⟩, ⟨areaIndex (0,7,9),true,(15421/125000)⟩,
   ⟨areaIndex (2,3,4),true,(76839/500000)⟩, ⟨areaIndex (0,3,9),true,(38589/200000)⟩, ⟨areaIndex (2,4,9),true,(76839/500000)⟩,
   ⟨areaIndex (1,2,3),true,(19759/125000)⟩, ⟨areaIndex (1,2,8),true,(338827/1000000)⟩, ⟨areaIndex (1,2,4),true,(366433/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(352121/1000000)⟩, ⟨areaIndex (0,3,4),true,(338827/1000000)⟩, ⟨areaIndex (3,7,9),true,(118023/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[282, 13, 311, 314, 42, 9, 321],⟨areaIndex (0,7,8),true,(133043/1000000)⟩⟩, .regular ⟨.polynomial 27,[2, 312, 13],⟨areaIndex (1,2,4),true,(366443/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 21, 301],⟨areaIndex (1,2,8),true,(338837/1000000)⟩⟩, .regular ⟨.polynomial 31,[1, 308, 319, 6, 261],⟨areaIndex (1,2,3),true,(6323/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[290, 4, 3, 327, 340, 0, 1],⟨areaIndex (1,2,7),true,(140819/1000000)⟩⟩, .regular ⟨.polynomial 28,[0, 24, 304],⟨areaIndex (1,2,8),true,(338839/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(338839/1000000)⟩, ⟨areaIndex (1,2,7),true,(140819/1000000)⟩, ⟨areaIndex (1,2,3),true,(6323/40000)⟩,
   ⟨areaIndex (1,2,8),true,(338837/1000000)⟩, ⟨areaIndex (1,2,4),true,(366443/1000000)⟩, ⟨areaIndex (0,7,8),true,(133043/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(765127/1000000)⟩, ⟨areaIndex (1,2,8),true,(338839/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(5251/50000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state23.contains) = true := by decide +kernel
  intro e he
  exact hb24 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhlhStage0
