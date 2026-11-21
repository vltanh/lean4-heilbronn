module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rpmpmmpLHLL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhllStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((121539/1000000),(140267/400000)), ((52933/500000),(499167/1000000)), ((592493/1000000),(870993/1000000)), ((104009/250000),(42103/50000)), ((592493/1000000),(870993/1000000)), ((545591/1000000),(1545591/2000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((176969/500000),(174631/250000)), ((318669/1000000),(129693/200000)), ((845329/2000000),(20973/31250)), ((654577/1000000),(905167/1000000)), ((760969/1000000),(1)), ((121541/1000000),(840139/2000000))]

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
   Bracket.fact (0,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(221699519509/400000000000)⟩, ⟨areaIndex (3,4,5),false,(113450099623/200000000000)⟩, ⟨areaIndex (2,5,9),false,(281903907041/500000000000)⟩,
   ⟨areaIndex (2,4,9),false,(407507/1000000)⟩, ⟨areaIndex (2,4,8),false,(896657/2000000)⟩, ⟨areaIndex (2,4,5),false,(870993/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(407507/1000000)⟩, ⟨areaIndex (1,5,9),false,(183863452321/250000000000)⟩, ⟨areaIndex (1,3,4),false,(172919912357/250000000000)⟩,
   ⟨areaIndex (1,2,4),false,(765127/1000000)⟩, ⟨areaIndex (0,5,9),false,(1302513/2000000)⟩, ⟨areaIndex (0,4,5),false,(1134479705409/2000000000000)⟩,
   ⟨areaIndex (0,3,8),false,(1318309145487/2000000000000)⟩, ⟨areaIndex (0,3,5),false,(1302513/2000000)⟩, ⟨areaIndex (0,3,4),false,(703973588979/1000000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(763766534157/2000000000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(86549900377/200000000000)⟩, ⟨areaIndex (2,3,4),true,(129007/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(484279718191/2000000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(96184283863/200000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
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
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (221699519509/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (113450099623/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (281903907041/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (407507/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (896657/2000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (183863452321/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5, 12]), ((-1),[0, 12])] (1302513/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (1134479705409/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[0])] (1302513/2000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (763766534157/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (86549900377/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (484279718191/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (96184283863/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation1 : Relation := .fan (1,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,2,3,4,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 3 1 2 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 3 1 4 5 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 3 2 5 7 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 4 0 3 5 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 4 2 5 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 7 0 4 5 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 4 8 0 1 3 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 5 7 2 3 4 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 5 9 0 1 4 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 5 9 0 3 4 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,5,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,4,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,2,4,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,3,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,4,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,5,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,5,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,5,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (4,5,7,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def terms29 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[(2,5,9),(0,5,9)]), ((1023/1000),[(2,5,9)]), ((1023/1000),[(0,2,9)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 5) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms32 : SignedPoly := [((1),[(0,4,5),(4,5,7)]), ((-1023/1000),[(0,4,5)]), ((-1023/1000),[(0,5,7)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((1),[(4,5,7),(0,4,5)]), ((-1023/1000),[(4,5,7)]), ((-1023/1000),[(0,4,7)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 1) (d := 0) (e := 5) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms36 : SignedPoly := [((1),[(3,4,5),(4,5,7)]), ((-1023/1000),[(3,4,5)]), ((1023/1000),[(3,4,7)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 3) (c := 9) (d := 7) (e := 5) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms37 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-1),[(2,4,5),(2,5,9)]), ((-20164/15625),[(2,4,5)]), ((20164/15625),[(4,5,9)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 9)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation41 : Relation := .fan (0,3,4) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,3,5) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (0,3,8) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,2,4) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (1,2,8) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (1,3,4) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (1,5,9) 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (2,5,9) 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (3,4,5) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨4,0,3,5,8⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 0 3 4 5 7 9

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 0 7 2 3 4 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 5 8 2 3 4 9

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 5 9 0 1 3 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (0,4,7,9)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (1,2,7,8)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (3,4,5,8)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (0,4,9) 7

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (4,5,8,9)

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .fan (4,5,9) 8

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 2 5 0 3 7 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   clause29_holds S hbox hs,
   clause30_holds S hbox hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 44, 18],⟨areaIndex (0,5,8),false,(9531/25000)⟩⟩, .regular ⟨.polynomial 1,[36, 35, 19],⟨areaIndex (1,4,5),true,(428139/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[55, 47, 54, 50, 16],⟨areaIndex (0,2,7),true,(117379/1000000)⟩⟩, .regular ⟨.polynomial 3,[56, 24, 53, 32, 9],⟨areaIndex (0,3,9),true,(13123/100000)⟩⟩,
   .regular ⟨.polynomial 4,[34, 25, 33, 27, 10],⟨areaIndex (3,5,9),true,(162433/1000000)⟩⟩, .regular ⟨.polynomial 5,[63, 23, 49, 3, 16],⟨areaIndex (1,4,8),true,(97247/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[58, 24, 50, 34, 17],⟨areaIndex (2,4,8),true,(105461/500000)⟩⟩, .regular ⟨.polynomial 7,[37, 22, 34, 2, 9],⟨areaIndex (3,5,7),true,(3927/40000)⟩⟩,
   .regular ⟨.polynomial 8,[59, 26, 52, 34, 12],⟨areaIndex (0,5,8),true,(31493/250000)⟩⟩, .regular ⟨.polynomial 9,[33, 68, 42, 62, 50, 57, 21],⟨areaIndex (1,2,7),true,(102677/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 58, 29, 69, 46, 59, 24],⟨areaIndex (1,5,7),true,(76971/500000)⟩⟩, .regular ⟨.polynomial 11,[38, 7, 26, 64, 36, 59, 24],⟨areaIndex (2,7,9),true,(50427/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(50427/500000)⟩, ⟨areaIndex (1,5,7),true,(76971/500000)⟩, ⟨areaIndex (1,2,7),true,(102677/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(31493/250000)⟩, ⟨areaIndex (3,5,7),true,(3927/40000)⟩, ⟨areaIndex (2,4,8),true,(105461/500000)⟩,
   ⟨areaIndex (1,4,8),true,(97247/1000000)⟩, ⟨areaIndex (3,5,9),true,(162433/1000000)⟩, ⟨areaIndex (0,3,9),true,(13123/100000)⟩,
   ⟨areaIndex (0,2,7),true,(117379/1000000)⟩, ⟨areaIndex (1,4,5),true,(428139/1000000)⟩, ⟨areaIndex (0,5,8),false,(9531/25000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[61, 48, 4, 70, 60, 10, 20],⟨areaIndex (0,5,7),true,(118499/1000000)⟩⟩, .regular ⟨.polynomial 13,[40, 7, 37, 11, 39, 49, 22],⟨areaIndex (5,7,8),true,(97771/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[60, 38, 32, 11, 58, 41, 13],⟨areaIndex (2,4,7),true,(119379/1000000)⟩⟩, .regular ⟨.polynomial 15,[74, 33, 54, 59, 72, 37, 28],⟨areaIndex (1,4,8),true,(25941/250000)⟩⟩,
   .regular ⟨.polynomial 16,[47, 31, 37, 43, 45, 35, 19],⟨areaIndex (3,5,7),true,(57169/500000)⟩⟩, .regular ⟨.polynomial 17,[75, 32, 53, 60, 73, 34, 24],⟨areaIndex (0,4,7),true,(26109/250000)⟩⟩,
   .regular ⟨.polynomial 18,[68, 33, 0, 13, 66, 35, 28],⟨areaIndex (3,4,7),true,(60211/500000)⟩⟩, .regular ⟨.polynomial 19,[67, 1, 0],⟨areaIndex (0,3,4),true,(158929/500000)⟩⟩,
   .regular ⟨.polynomial 20,[68, 7, 3],⟨areaIndex (0,3,5),true,(325837/1000000)⟩⟩, .regular ⟨.polynomial 21,[65, 12, 39],⟨areaIndex (0,4,5),true,(77993/250000)⟩⟩,
   .regular ⟨.polynomial 22,[12, 58, 7],⟨areaIndex (1,2,4),true,(19691/62500)⟩⟩, .regular ⟨.polynomial 23,[61, 59, 4],⟨areaIndex (1,3,4),true,(153211/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(153211/500000)⟩, ⟨areaIndex (1,2,4),true,(19691/62500)⟩, ⟨areaIndex (0,4,5),true,(77993/250000)⟩,
   ⟨areaIndex (0,3,5),true,(325837/1000000)⟩, ⟨areaIndex (0,3,4),true,(158929/500000)⟩, ⟨areaIndex (3,4,7),true,(60211/500000)⟩,
   ⟨areaIndex (0,4,7),true,(26109/250000)⟩, ⟨areaIndex (3,5,7),true,(57169/500000)⟩, ⟨areaIndex (1,4,8),true,(25941/250000)⟩,
   ⟨areaIndex (2,4,7),true,(119379/1000000)⟩, ⟨areaIndex (5,7,8),true,(97771/1000000)⟩, ⟨areaIndex (0,5,7),true,(118499/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[8, 58, 42],⟨areaIndex (1,4,5),true,(438903/1000000)⟩⟩, .regular ⟨.polynomial 25,[14, 57, 40],⟨areaIndex (1,5,9),true,(169971/500000)⟩⟩,
   .regular ⟨.polynomial 26,[53, 50, 12],⟨areaIndex (2,5,8),true,(283771/1000000)⟩⟩, .regular ⟨.polynomial 27,[54, 15, 42],⟨areaIndex (2,5,9),true,(143427/500000)⟩⟩,
   .regular ⟨.polynomial 28,[46, 44, 14],⟨areaIndex (4,5,7),true,(283771/1000000)⟩⟩, .regular ⟨.polynomial 29,[57],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 30,[2],⟨areaIndex (4,5,9),false,(356573/500000)⟩⟩, .support 31 ⟨areaIndex (2,5,9), areaIndex (0,5,9), areaIndex (0,2,9), (1023/1000)⟩ [3, 41] ⟨areaIndex (0,2,9),true,(52119/500000)⟩,
   .support 32 ⟨areaIndex (0,4,5), areaIndex (4,5,7), areaIndex (0,5,7), (1023/1000)⟩ [10, 32] ⟨areaIndex (0,5,7),true,(142949/1000000)⟩, .support 33 ⟨areaIndex (4,5,7), areaIndex (0,4,5), areaIndex (0,4,7), (1023/1000)⟩ [4, 44] ⟨areaIndex (0,4,7),true,(126423/1000000)⟩,
   .support 34 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [11, 42] ⟨areaIndex (1,2,3),true,(102037/1000000)⟩, .support 35 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [6, 36] ⟨areaIndex (3,5,7),true,(6321/50000)⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(6321/50000)⟩, ⟨areaIndex (1,2,3),true,(102037/1000000)⟩, ⟨areaIndex (0,4,7),true,(126423/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(142949/1000000)⟩, ⟨areaIndex (0,2,9),true,(52119/500000)⟩, ⟨areaIndex (4,5,9),false,(356573/500000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (4,5,7),true,(283771/1000000)⟩, ⟨areaIndex (2,5,9),true,(143427/500000)⟩,
   ⟨areaIndex (2,5,8),true,(283771/1000000)⟩, ⟨areaIndex (1,5,9),true,(169971/500000)⟩, ⟨areaIndex (1,4,5),true,(438903/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.support 36 ⟨areaIndex (3,4,5), areaIndex (4,5,7), areaIndex (3,4,7), (1023/1000)⟩ [59, 36] ⟨areaIndex (3,4,7),true,(127841/1000000)⟩, .regular ⟨.polynomial 37,[15],⟨areaIndex (0,2,5),true,(77993/250000)⟩⟩,
   .regular ⟨.polynomial 38,[61],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 39,[67],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,2, false⟩,[54, 3, 6, 88, 93, 92],⟨areaIndex (0,2,7),true,(65717/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[55, 4, 7, 89, 101, 6, 18],⟨areaIndex (1,2,7),true,(61979/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[55, 6, 9, 90, 101, 81],⟨areaIndex (1,3,7),true,(1229/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[56, 7, 10, 91, 97, 80, 17],⟨areaIndex (1,7,9),true,(128263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[57, 8, 11, 92, 97, 74],⟨areaIndex (2,3,7),true,(5963/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[58, 9, 12, 93, 13, 74, 17],⟨areaIndex (2,7,9),true,(7679/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,4,5, true⟩,[59, 10, 13, 94, 57, 47],⟨areaIndex (4,5,7),false,(97249/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[58, 65, 38, 91, 103, 83, 36],⟨areaIndex (1,7,8),true,(102991/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(102991/1000000)⟩, ⟨areaIndex (4,5,7),false,(97249/200000)⟩, ⟨areaIndex (2,7,9),true,(7679/62500)⟩,
   ⟨areaIndex (2,3,7),true,(5963/50000)⟩, ⟨areaIndex (1,7,9),true,(128263/1000000)⟩, ⟨areaIndex (1,3,7),true,(1229/12500)⟩,
   ⟨areaIndex (1,2,7),true,(61979/500000)⟩, ⟨areaIndex (0,2,7),true,(65717/500000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(77993/250000)⟩, ⟨areaIndex (3,4,7),true,(127841/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[59, 66, 39, 92, 10, 53],⟨areaIndex (2,5,8),false,(534243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[60, 67, 40, 93, 29, 72],⟨areaIndex (3,4,8),true,(19571/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[61, 68, 41, 94, 46, 71, 45],⟨areaIndex (3,8,9),true,(110651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[61, 66, 93, 18, 31, 74, 72],⟨areaIndex (3,4,7),true,(15167/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[62, 67, 94, 19, 99, 72, 1],⟨areaIndex (3,7,8),true,(24687/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[62, 38, 89, 11, 108, 104, 97],⟨areaIndex (0,7,8),true,(123907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[62, 2, 90, 11, 111, 33, 32],⟨areaIndex (0,5,7),true,(19429/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[62, 70, 11, 44, 31, 78, 76],⟨areaIndex (3,4,7),true,(76213/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[17, 20, 83, 11, 116, 115, 113],⟨areaIndex (0,1,7),true,(50351/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[62, 75, 30, 50, 117, 115, 114],⟨areaIndex (0,1,8),true,(116461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[63, 76, 31, 51, 20, 36],⟨areaIndex (0,5,8),true,(134951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[10, 45, 83, 86, 87, 52],⟨areaIndex (2,4,7),true,(157527/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(157527/1000000)⟩, ⟨areaIndex (0,5,8),true,(134951/1000000)⟩, ⟨areaIndex (0,1,8),true,(116461/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(50351/500000)⟩, ⟨areaIndex (3,4,7),true,(76213/500000)⟩, ⟨areaIndex (0,5,7),true,(19429/125000)⟩,
   ⟨areaIndex (0,7,8),true,(123907/1000000)⟩, ⟨areaIndex (3,7,8),true,(24687/200000)⟩, ⟨areaIndex (3,4,7),true,(15167/100000)⟩,
   ⟨areaIndex (3,8,9),true,(110651/1000000)⟩, ⟨areaIndex (3,4,8),true,(19571/200000)⟩, ⟨areaIndex (2,5,8),false,(534243/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,3, true⟩,[61, 78, 80, 10, 74, 73],⟨areaIndex (0,3,8),false,(72433/125000)⟩⟩, .support 40 ⟨areaIndex (2,4,5), areaIndex (2,5,9), areaIndex (4,5,9), (20164/15625)⟩ [89, 63] ⟨areaIndex (4,5,9),true,(97699/250000)⟩,
   .regular ⟨.polynomial 41,[110, 28, 6],⟨areaIndex (0,3,4),true,(371849/1000000)⟩⟩, .regular ⟨.polynomial 42,[111, 8, 27],⟨areaIndex (0,3,5),true,(93713/250000)⟩⟩,
   .regular ⟨.polynomial 43,[112, 10, 11],⟨areaIndex (0,3,8),true,(170171/500000)⟩⟩, .regular ⟨.polynomial 0,[109, 6, 83],⟨areaIndex (0,4,5),true,(320951/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[24, 102, 6],⟨areaIndex (1,2,4),true,(74897/200000)⟩⟩, .regular ⟨.polynomial 45,[25, 19, 91],⟨areaIndex (1,2,8),true,(319949/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[25, 104, 12],⟨areaIndex (1,3,4),true,(171873/500000)⟩⟩, .regular ⟨.polynomial 47,[58, 25, 84],⟨areaIndex (1,5,9),true,(75041/200000)⟩⟩,
   .regular ⟨.polynomial 48,[97, 24, 85],⟨areaIndex (2,5,9),true,(4826/15625)⟩⟩, .regular ⟨.polynomial 49,[21, 91, 89],⟨areaIndex (3,4,5),true,(56771/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(56771/200000)⟩, ⟨areaIndex (2,5,9),true,(4826/15625)⟩, ⟨areaIndex (1,5,9),true,(75041/200000)⟩,
   ⟨areaIndex (1,3,4),true,(171873/500000)⟩, ⟨areaIndex (1,2,8),true,(319949/1000000)⟩, ⟨areaIndex (1,2,4),true,(74897/200000)⟩,
   ⟨areaIndex (0,4,5),true,(320951/1000000)⟩, ⟨areaIndex (0,3,8),true,(170171/500000)⟩, ⟨areaIndex (0,3,5),true,(93713/250000)⟩,
   ⟨areaIndex (0,3,4),true,(371849/1000000)⟩, ⟨areaIndex (4,5,9),true,(97699/250000)⟩, ⟨areaIndex (0,3,8),false,(72433/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 50,[5, 101, 112, 103, 42],⟨areaIndex (1,2,3),true,(76511/500000)⟩⟩, .regular ⟨.polynomial 51,[104, 2, 102, 101, 34],⟨areaIndex (2,4,9),true,(144781/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[127, 95, 11, 103, 34],⟨areaIndex (0,3,9),true,(202981/1000000)⟩⟩, .regular ⟨.polynomial 52,[2, 96, 6, 104, 35],⟨areaIndex (1,3,9),true,(75489/500000)⟩⟩,
   .regular ⟨.polynomial 4,[106, 97, 105, 4, 36],⟨areaIndex (3,5,9),true,(217791/1000000)⟩⟩, .regular ⟨.polynomial 53,[14, 95, 121, 5, 88],⟨areaIndex (3,4,8),true,(107503/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[106, 99, 4, 6, 47],⟨areaIndex (2,3,4),true,(14813/100000)⟩⟩, .regular ⟨.polynomial 55,[41, 97, 13, 52, 84],⟨areaIndex (0,5,8),true,(137877/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[104, 139, 32, 133, 12, 128, 19],⟨areaIndex (1,2,7),true,(128473/1000000)⟩⟩, .regular ⟨.polynomial 10,[56, 129, 52, 140, 117, 17, 95],⟨areaIndex (1,5,7),true,(84531/500000)⟩⟩,
   .regular ⟨.polynomial 56,[53, 7, 97, 19, 20, 130, 95],⟨areaIndex (4,7,9),true,(3947/20000)⟩⟩, .regular ⟨.polynomial 57,[104, 42, 9, 131, 112, 49, 43],⟨areaIndex (0,7,9),true,(12237/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(12237/100000)⟩, ⟨areaIndex (4,7,9),true,(3947/20000)⟩, ⟨areaIndex (1,5,7),true,(84531/500000)⟩,
   ⟨areaIndex (1,2,7),true,(128473/1000000)⟩, ⟨areaIndex (0,5,8),true,(137877/1000000)⟩, ⟨areaIndex (2,3,4),true,(14813/100000)⟩,
   ⟨areaIndex (3,4,8),true,(107503/1000000)⟩, ⟨areaIndex (3,5,9),true,(217791/1000000)⟩, ⟨areaIndex (1,3,9),true,(75489/500000)⟩,
   ⟨areaIndex (0,3,9),true,(202981/1000000)⟩, ⟨areaIndex (2,4,9),true,(144781/1000000)⟩, ⟨areaIndex (1,2,3),true,(76511/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 13,[111, 68, 108, 59, 57, 120, 93],⟨areaIndex (5,7,8),true,(25113/250000)⟩⟩, .regular ⟨.polynomial 15,[144, 103, 124, 129, 142, 7, 98],⟨areaIndex (1,4,8),true,(21167/200000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 101, 107, 113, 115, 57, 56],⟨areaIndex (3,5,7),true,(19941/125000)⟩⟩, .regular ⟨.polynomial 58,[108, 60, 13, 107, 116, 105, 47],⟨areaIndex (5,8,9),true,(15851/100000)⟩⟩,
   .regular ⟨.polynomial 59,[147, 103, 136, 18, 31, 11, 98],⟨areaIndex (1,3,7),true,(13633/125000)⟩⟩, .regular ⟨.polynomial 20,[137, 34, 2],⟨areaIndex (0,3,5),true,(10199/25000)⟩⟩,
   .regular ⟨.polynomial 21,[134, 10, 108],⟨areaIndex (0,4,5),true,(323877/1000000)⟩⟩, .regular ⟨.polynomial 60,[57, 7, 8],⟨areaIndex (0,4,9),true,(446143/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[11, 44, 116],⟨areaIndex (1,2,8),true,(20279/62500)⟩⟩, .regular ⟨.polynomial 24,[7, 127, 111],⟨areaIndex (1,4,5),true,(220487/500000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 50, 109],⟨areaIndex (1,5,9),true,(15613/40000)⟩⟩, .regular ⟨.polynomial 26,[122, 119, 10],⟨areaIndex (2,5,8),true,(71613/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(71613/250000)⟩, ⟨areaIndex (1,5,9),true,(15613/40000)⟩, ⟨areaIndex (1,4,5),true,(220487/500000)⟩,
   ⟨areaIndex (1,2,8),true,(20279/62500)⟩, ⟨areaIndex (0,4,9),true,(446143/1000000)⟩, ⟨areaIndex (0,4,5),true,(323877/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(10199/25000)⟩, ⟨areaIndex (1,3,7),true,(13633/125000)⟩, ⟨areaIndex (5,8,9),true,(15851/100000)⟩,
   ⟨areaIndex (3,5,7),true,(19941/125000)⟩, ⟨areaIndex (1,4,8),true,(21167/200000)⟩, ⟨areaIndex (5,7,8),true,(25113/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 62,[18, 116, 114],⟨areaIndex (3,4,5),true,(293503/1000000)⟩⟩, .regular ⟨.polynomial 28,[115, 113, 12],⟨areaIndex (4,5,7),true,(71613/250000)⟩⟩,
   .regular ⟨.polynomial 30,[27],⟨areaIndex (4,5,9),false,(10799/15625)⟩⟩, .support 31 ⟨areaIndex (2,5,9), areaIndex (0,5,9), areaIndex (0,2,9), (1023/1000)⟩ [28, 109] ⟨areaIndex (0,2,9),true,(28059/250000)⟩,
   .support 32 ⟨areaIndex (0,4,5), areaIndex (4,5,7), areaIndex (0,5,7), (1023/1000)⟩ [9, 53] ⟨areaIndex (0,5,7),true,(84967/500000)⟩, .support 33 ⟨areaIndex (4,5,7), areaIndex (0,4,5), areaIndex (0,4,7), (1023/1000)⟩ [3, 112] ⟨areaIndex (0,4,7),true,(63809/500000)⟩,
   .support 36 ⟨areaIndex (3,4,5), areaIndex (4,5,7), areaIndex (3,4,7), (1023/1000)⟩ [5, 55] ⟨areaIndex (3,4,7),true,(153997/1000000)⟩, .regular ⟨.polynomial 37,[12],⟨areaIndex (0,2,5),true,(323877/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[7],⟨areaIndex (2,3,5),false,(706497/1000000)⟩⟩, .regular ⟨.polynomial 39,[26],⟨areaIndex (2,4,5),false,(85187/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,2, false⟩,[120, 3, 4, 154, 159, 158],⟨areaIndex (0,2,7),true,(4123/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[120, 20, 6, 155, 161, 31, 12],⟨areaIndex (1,7,9),true,(75293/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(75293/500000)⟩, ⟨areaIndex (0,2,7),true,(4123/31250)⟩, ⟨areaIndex (2,4,5),false,(85187/100000)⟩,
   ⟨areaIndex (2,3,5),false,(706497/1000000)⟩, ⟨areaIndex (0,2,5),true,(323877/1000000)⟩, ⟨areaIndex (3,4,7),true,(153997/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(63809/500000)⟩, ⟨areaIndex (0,5,7),true,(84967/500000)⟩, ⟨areaIndex (0,2,9),true,(28059/250000)⟩,
   ⟨areaIndex (4,5,9),false,(10799/15625)⟩, ⟨areaIndex (4,5,7),true,(71613/250000)⟩, ⟨areaIndex (3,4,5),true,(293503/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[121, 21, 7, 156, 8, 137, 37],⟨areaIndex (2,7,9),true,(128537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[48, 56, 55, 157, 169, 36, 16],⟨areaIndex (1,2,7),true,(71491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[121, 128, 30, 154, 53, 146, 28],⟨areaIndex (1,7,8),true,(106733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[122, 129, 31, 155, 7, 5],⟨areaIndex (2,5,8),false,(519439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[123, 130, 32, 156, 49, 15],⟨areaIndex (3,4,8),true,(21817/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[124, 131, 33, 157, 38, 134, 36],⟨areaIndex (3,8,9),true,(131491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[125, 132, 34, 158, 22, 52],⟨areaIndex (4,8,9),true,(137217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[125, 130, 31, 14, 52, 18, 136],⟨areaIndex (3,4,7),true,(85247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[126, 131, 32, 15, 51, 136, 2],⟨areaIndex (3,7,8),true,(34591/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[125, 1, 153, 28, 174, 27, 26],⟨areaIndex (0,5,7),true,(21469/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[126, 2, 154, 29, 60, 53, 162],⟨areaIndex (0,7,8),true,(132039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[13, 21, 146, 59, 179, 177, 176],⟨areaIndex (0,1,7),true,(100861/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(100861/1000000)⟩, ⟨areaIndex (0,7,8),true,(132039/1000000)⟩, ⟨areaIndex (0,5,7),true,(21469/125000)⟩,
   ⟨areaIndex (3,7,8),true,(34591/250000)⟩, ⟨areaIndex (3,4,7),true,(85247/500000)⟩, ⟨areaIndex (4,8,9),true,(137217/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(131491/1000000)⟩, ⟨areaIndex (3,4,8),true,(21817/200000)⟩, ⟨areaIndex (2,5,8),false,(519439/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(106733/1000000)⟩, ⟨areaIndex (1,2,7),true,(71491/500000)⟩, ⟨areaIndex (2,7,9),true,(128537/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[14, 138, 24, 113, 180, 178, 177],⟨areaIndex (0,1,8),true,(58607/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[15, 139, 25, 114, 17, 30],⟨areaIndex (0,5,8),true,(28853/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[10, 37, 146, 149, 150, 115],⟨areaIndex (2,4,7),true,(5063/31250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,3, true⟩,[24, 35, 8, 141, 137, 136, 48],⟨areaIndex (0,3,8),false,(571467/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[172, 22, 8],⟨areaIndex (0,3,4),true,(48889/125000)⟩⟩, .regular ⟨.polynomial 42,[173, 7, 38],⟨areaIndex (0,3,5),true,(10607/25000)⟩⟩,
   .regular ⟨.polynomial 43,[174, 7, 9],⟨areaIndex (0,3,8),true,(363403/1000000)⟩⟩, .regular ⟨.polynomial 0,[171, 5, 145],⟨areaIndex (0,4,5),true,(66053/200000)⟩⟩,
   .regular ⟨.polynomial 63,[26, 44, 45],⟨areaIndex (0,4,9),true,(223669/500000)⟩⟩, .regular ⟨.polynomial 44,[19, 165, 6],⟨areaIndex (1,2,4),true,(198999/500000)⟩⟩,
   .regular ⟨.polynomial 45,[20, 19, 154],⟨areaIndex (1,2,8),true,(68543/200000)⟩⟩, .regular ⟨.polynomial 46,[42, 167, 15],⟨areaIndex (1,3,4),true,(186279/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(186279/500000)⟩, ⟨areaIndex (1,2,8),true,(68543/200000)⟩, ⟨areaIndex (1,2,4),true,(198999/500000)⟩,
   ⟨areaIndex (0,4,9),true,(223669/500000)⟩, ⟨areaIndex (0,4,5),true,(66053/200000)⟩, ⟨areaIndex (0,3,8),true,(363403/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(10607/25000)⟩, ⟨areaIndex (0,3,4),true,(48889/125000)⟩, ⟨areaIndex (0,3,8),false,(571467/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(5063/31250)⟩, ⟨areaIndex (0,5,8),true,(28853/200000)⟩, ⟨areaIndex (0,1,8),true,(58607/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 47,[50, 24, 147],⟨areaIndex (1,5,9),true,(51581/125000)⟩⟩, .regular ⟨.polynomial 48,[160, 24, 148],⟨areaIndex (2,5,9),true,(314537/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[21, 154, 152],⟨areaIndex (3,4,5),true,(59017/200000)⟩⟩, .regular ⟨.polynomial 50,[5, 164, 175, 56, 105],⟨areaIndex (1,2,3),true,(8299/50000)⟩⟩,
   .regular ⟨.polynomial 51,[57, 2, 165, 164, 31],⟨areaIndex (2,4,9),true,(157303/1000000)⟩⟩, .regular ⟨.polynomial 3,[190, 158, 12, 166, 97],⟨areaIndex (0,3,9),true,(52209/250000)⟩⟩,
   .regular ⟨.polynomial 52,[2, 159, 6, 167, 98],⟨areaIndex (1,3,9),true,(163673/1000000)⟩⟩, .regular ⟨.polynomial 4,[169, 160, 168, 4, 99],⟨areaIndex (3,5,9),true,(55301/250000)⟩⟩,
   .regular ⟨.polynomial 53,[15, 158, 184, 5, 151],⟨areaIndex (3,4,8),true,(112503/1000000)⟩⟩, .regular ⟨.polynomial 64,[185, 79, 12, 159, 152],⟨areaIndex (4,8,9),true,(137413/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[170, 163, 5, 7, 43],⟨areaIndex (2,3,4),true,(80273/500000)⟩⟩, .regular ⟨.polynomial 55,[39, 161, 15, 47, 37],⟨areaIndex (0,5,8),true,(146413/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(146413/1000000)⟩, ⟨areaIndex (2,3,4),true,(80273/500000)⟩, ⟨areaIndex (4,8,9),true,(137413/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(112503/1000000)⟩, ⟨areaIndex (3,5,9),true,(55301/250000)⟩, ⟨areaIndex (1,3,9),true,(163673/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(52209/250000)⟩, ⟨areaIndex (2,4,9),true,(157303/1000000)⟩, ⟨areaIndex (1,2,3),true,(8299/50000)⟩,
   ⟨areaIndex (3,4,5),true,(59017/200000)⟩, ⟨areaIndex (2,5,9),true,(314537/1000000)⟩, ⟨areaIndex (1,5,9),true,(51581/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 10,[50, 192, 46, 203, 180, 18, 158],⟨areaIndex (1,5,7),true,(176447/1000000)⟩⟩, .regular ⟨.polynomial 56,[47, 7, 160, 20, 83, 193, 158],⟨areaIndex (4,7,9),true,(25439/125000)⟩⟩,
   .regular ⟨.polynomial 57,[167, 39, 9, 194, 175, 44, 106],⟨areaIndex (0,7,9),true,(126691/1000000)⟩⟩, .regular ⟨.polynomial 13,[174, 61, 171, 53, 51, 183, 156],⟨areaIndex (5,7,8),true,(101281/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[207, 166, 187, 192, 205, 7, 161],⟨areaIndex (1,4,8),true,(106549/1000000)⟩⟩, .regular ⟨.polynomial 16,[6, 164, 170, 176, 178, 51, 119],⟨areaIndex (3,5,7),true,(164117/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[171, 54, 13, 170, 179, 168, 110],⟨areaIndex (5,8,9),true,(163131/1000000)⟩⟩, .regular ⟨.polynomial 59,[210, 166, 199, 18, 31, 11, 161],⟨areaIndex (1,3,7),true,(7187/62500)⟩⟩,
   .regular ⟨.polynomial 20,[200, 34, 2],⟨areaIndex (0,3,5),true,(428869/1000000)⟩⟩, .regular ⟨.polynomial 21,[197, 9, 171],⟨areaIndex (0,4,5),true,(332413/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[52, 7, 8],⟨areaIndex (0,4,9),true,(457821/1000000)⟩⟩, .regular ⟨.polynomial 24,[6, 189, 173],⟨areaIndex (1,4,5),true,(55211/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(55211/125000)⟩, ⟨areaIndex (0,4,9),true,(457821/1000000)⟩, ⟨areaIndex (0,4,5),true,(332413/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(428869/1000000)⟩, ⟨areaIndex (1,3,7),true,(7187/62500)⟩, ⟨areaIndex (5,8,9),true,(163131/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(164117/1000000)⟩, ⟨areaIndex (1,4,8),true,(106549/1000000)⟩, ⟨areaIndex (5,7,8),true,(101281/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(126691/1000000)⟩, ⟨areaIndex (4,7,9),true,(25439/125000)⟩, ⟨areaIndex (1,5,7),true,(176447/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 25,[11, 48, 171],⟨areaIndex (1,5,9),true,(420033/1000000)⟩⟩, .regular ⟨.polynomial 26,[184, 181, 9],⟨areaIndex (2,5,8),true,(287281/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[17, 178, 176],⟨areaIndex (3,4,5),true,(298503/1000000)⟩⟩, .regular ⟨.polynomial 28,[177, 175, 11],⟨areaIndex (4,5,7),true,(287281/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[178, 18, 9],⟨areaIndex (4,5,9),true,(49193/125000)⟩⟩, .regular ⟨.polynomial 30,[27],⟨areaIndex (4,5,9),false,(685463/1000000)⟩⟩,
   .support 31 ⟨areaIndex (2,5,9), areaIndex (0,5,9), areaIndex (0,2,9), (1023/1000)⟩ [28, 172] ⟨areaIndex (0,2,9),true,(57149/500000)⟩, .support 32 ⟨areaIndex (0,4,5), areaIndex (4,5,7), areaIndex (0,5,7), (1023/1000)⟩ [9, 116] ⟨areaIndex (0,5,7),true,(43603/250000)⟩,
   .support 33 ⟨areaIndex (4,5,7), areaIndex (0,4,5), areaIndex (0,4,7), (1023/1000)⟩ [4, 175] ⟨areaIndex (0,4,7),true,(127987/1000000)⟩, .regular ⟨.polynomial 37,[11],⟨areaIndex (0,2,5),true,(332413/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[7],⟨areaIndex (2,3,5),false,(701497/1000000)⟩⟩, .regular ⟨.polynomial 39,[24],⟨areaIndex (2,4,5),false,(419727/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(419727/500000)⟩, ⟨areaIndex (2,3,5),false,(701497/1000000)⟩, ⟨areaIndex (0,2,5),true,(332413/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(127987/1000000)⟩, ⟨areaIndex (0,5,7),true,(43603/250000)⟩, ⟨areaIndex (0,2,9),true,(57149/500000)⟩,
   ⟨areaIndex (4,5,9),false,(685463/1000000)⟩, ⟨areaIndex (4,5,9),true,(49193/125000)⟩, ⟨areaIndex (4,5,7),true,(287281/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(298503/1000000)⟩, ⟨areaIndex (2,5,8),true,(287281/1000000)⟩, ⟨areaIndex (1,5,9),true,(420033/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,0,2, false⟩,[182, 52, 3, 216, 221, 220],⟨areaIndex (0,2,7),true,(33023/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[182, 19, 5, 217, 223, 30, 12],⟨areaIndex (1,7,9),true,(158627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[183, 20, 6, 218, 7, 199, 36],⟨areaIndex (2,7,9),true,(65001/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[47, 54, 52, 219, 231, 35, 40],⟨areaIndex (1,2,7),true,(301/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[183, 190, 28, 216, 52, 208, 27],⟨areaIndex (1,7,8),true,(10797/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[184, 191, 29, 217, 7, 5],⟨areaIndex (2,5,8),false,(101939/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[185, 192, 30, 218, 49, 15],⟨areaIndex (3,4,8),true,(113063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[186, 193, 31, 219, 37, 196, 35],⟨areaIndex (3,8,9),true,(13301/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[187, 194, 32, 220, 21, 15],⟨areaIndex (4,8,9),true,(69791/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[187, 192, 30, 13, 52, 18, 198],⟨areaIndex (3,4,7),true,(175547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[188, 193, 31, 14, 51, 198, 2],⟨areaIndex (3,7,8),true,(17791/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[187, 1, 215, 27, 236, 26, 25],⟨areaIndex (0,5,7),true,(177961/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(177961/1000000)⟩, ⟨areaIndex (3,7,8),true,(17791/125000)⟩, ⟨areaIndex (3,4,7),true,(175547/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(69791/500000)⟩, ⟨areaIndex (3,8,9),true,(13301/100000)⟩, ⟨areaIndex (3,4,8),true,(113063/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(101939/200000)⟩, ⟨areaIndex (1,7,8),true,(10797/100000)⟩, ⟨areaIndex (1,2,7),true,(301/2000)⟩,
   ⟨areaIndex (2,7,9),true,(65001/500000)⟩, ⟨areaIndex (1,7,9),true,(158627/1000000)⟩, ⟨areaIndex (0,2,7),true,(33023/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[188, 2, 216, 28, 59, 53, 224],⟨areaIndex (0,7,8),true,(67751/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[13, 21, 208, 58, 241, 239, 238],⟨areaIndex (0,1,7),true,(100977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[14, 200, 24, 175, 242, 240, 239],⟨areaIndex (0,1,8),true,(117643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[15, 201, 25, 176, 17, 29],⟨areaIndex (0,5,8),true,(75293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[10, 36, 208, 211, 212, 177],⟨areaIndex (2,4,7),true,(165113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,3, true⟩,[23, 34, 8, 203, 199, 198, 47],⟨areaIndex (0,3,8),false,(284697/500000)⟩⟩,
   .regular ⟨.polynomial 41,[234, 21, 8],⟨areaIndex (0,3,4),true,(198267/500000)⟩⟩, .regular ⟨.polynomial 42,[235, 7, 37],⟨areaIndex (0,3,5),true,(217539/500000)⟩⟩,
   .regular ⟨.polynomial 43,[236, 7, 9],⟨areaIndex (0,3,8),true,(37083/100000)⟩⟩, .regular ⟨.polynomial 0,[233, 5, 207],⟨areaIndex (0,4,5),true,(168293/500000)⟩⟩,
   .regular ⟨.polynomial 63,[25, 43, 44],⟨areaIndex (0,4,9),true,(45819/100000)⟩⟩, .regular ⟨.polynomial 44,[19, 227, 6],⟨areaIndex (1,2,4),true,(408613/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(408613/1000000)⟩, ⟨areaIndex (0,4,9),true,(45819/100000)⟩, ⟨areaIndex (0,4,5),true,(168293/500000)⟩,
   ⟨areaIndex (0,3,8),true,(37083/100000)⟩, ⟨areaIndex (0,3,5),true,(217539/500000)⟩, ⟨areaIndex (0,3,4),true,(198267/500000)⟩,
   ⟨areaIndex (0,3,8),false,(284697/500000)⟩, ⟨areaIndex (2,4,7),true,(165113/1000000)⟩, ⟨areaIndex (0,5,8),true,(75293/500000)⟩,
   ⟨areaIndex (0,1,8),true,(117643/1000000)⟩, ⟨areaIndex (0,1,7),true,(100977/1000000)⟩, ⟨areaIndex (0,7,8),true,(67751/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 45,[20, 19, 216],⟨areaIndex (1,2,8),true,(35147/100000)⟩⟩, .regular ⟨.polynomial 46,[41, 229, 15],⟨areaIndex (1,3,4),true,(383539/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[49, 24, 209],⟨areaIndex (1,5,9),true,(214037/500000)⟩⟩, .regular ⟨.polynomial 48,[222, 24, 210],⟨areaIndex (2,5,9),true,(158001/500000)⟩⟩,
   .regular ⟨.polynomial 49,[21, 216, 214],⟨areaIndex (3,4,5),true,(299063/1000000)⟩⟩, .regular ⟨.polynomial 66,[215, 20, 46],⟨areaIndex (4,5,9),true,(395713/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[6, 227, 238, 55, 168],⟨areaIndex (1,2,3),true,(172979/1000000)⟩⟩, .regular ⟨.polynomial 51,[56, 3, 228, 227, 32],⟨areaIndex (2,4,9),true,(82163/500000)⟩⟩,
   .regular ⟨.polynomial 3,[253, 221, 13, 229, 160],⟨areaIndex (0,3,9),true,(52621/250000)⟩⟩, .regular ⟨.polynomial 52,[2, 222, 7, 230, 161],⟨areaIndex (1,3,9),true,(169137/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[232, 223, 231, 5, 162],⟨areaIndex (3,5,9),true,(222413/1000000)⟩⟩, .regular ⟨.polynomial 53,[16, 221, 247, 6, 214],⟨areaIndex (3,4,8),true,(28511/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(28511/250000)⟩, ⟨areaIndex (3,5,9),true,(222413/1000000)⟩, ⟨areaIndex (1,3,9),true,(169137/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(52621/250000)⟩, ⟨areaIndex (2,4,9),true,(82163/500000)⟩, ⟨areaIndex (1,2,3),true,(172979/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(395713/1000000)⟩, ⟨areaIndex (3,4,5),true,(299063/1000000)⟩, ⟨areaIndex (2,5,9),true,(158001/500000)⟩,
   ⟨areaIndex (1,5,9),true,(214037/500000)⟩, ⟨areaIndex (1,3,4),true,(383539/1000000)⟩, ⟨areaIndex (1,2,8),true,(35147/100000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 64,[248, 6, 13, 222, 215],⟨areaIndex (4,8,9),true,(69999/500000)⟩⟩, .regular ⟨.polynomial 54,[233, 226, 5, 8, 43],⟨areaIndex (2,3,4),true,(41463/250000)⟩⟩,
   .regular ⟨.polynomial 55,[40, 224, 16, 48, 38],⟨areaIndex (0,5,8),true,(76007/500000)⟩⟩, .regular ⟨.polynomial 10,[51, 255, 47, 266, 243, 19, 221],⟨areaIndex (1,5,7),true,(44537/250000)⟩⟩,
   .regular ⟨.polynomial 56,[48, 7, 223, 21, 10, 256, 221],⟨areaIndex (4,7,9),true,(205981/1000000)⟩⟩, .regular ⟨.polynomial 57,[230, 40, 9, 257, 238, 44, 169],⟨areaIndex (0,7,9),true,(25797/200000)⟩⟩,
   .regular ⟨.polynomial 13,[237, 61, 234, 54, 52, 246, 219],⟨areaIndex (5,7,8),true,(20311/200000)⟩⟩, .regular ⟨.polynomial 15,[270, 229, 250, 255, 268, 7, 224],⟨areaIndex (1,4,8),true,(106769/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 227, 233, 239, 241, 52, 182],⟨areaIndex (3,5,7),true,(165981/1000000)⟩⟩, .regular ⟨.polynomial 58,[234, 55, 13, 233, 242, 231, 173],⟨areaIndex (5,8,9),true,(165517/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[273, 229, 262, 19, 32, 11, 224],⟨areaIndex (1,3,7),true,(58711/500000)⟩⟩, .regular ⟨.polynomial 20,[263, 35, 2],⟨areaIndex (0,3,5),true,(218471/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(218471/500000)⟩, ⟨areaIndex (1,3,7),true,(58711/500000)⟩, ⟨areaIndex (5,8,9),true,(165517/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(165981/1000000)⟩, ⟨areaIndex (1,4,8),true,(106769/1000000)⟩, ⟨areaIndex (5,7,8),true,(20311/200000)⟩,
   ⟨areaIndex (0,7,9),true,(25797/200000)⟩, ⟨areaIndex (4,7,9),true,(205981/1000000)⟩, ⟨areaIndex (1,5,7),true,(44537/250000)⟩,
   ⟨areaIndex (0,5,8),true,(76007/500000)⟩, ⟨areaIndex (2,3,4),true,(41463/250000)⟩, ⟨areaIndex (4,8,9),true,(69999/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 21,[260, 9, 234],⟨areaIndex (0,4,5),true,(169007/500000)⟩⟩, .regular ⟨.polynomial 60,[52, 7, 8],⟨areaIndex (0,4,9),true,(462953/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 252, 236],⟨areaIndex (1,4,5),true,(110477/250000)⟩⟩, .regular ⟨.polynomial 25,[11, 49, 234],⟨areaIndex (1,5,9),true,(17191/40000)⟩⟩,
   .regular ⟨.polynomial 26,[247, 244, 9],⟨areaIndex (2,5,8),true,(57511/200000)⟩⟩, .regular ⟨.polynomial 62,[17, 241, 239],⟨areaIndex (3,4,5),true,(75011/250000)⟩⟩,
   .regular ⟨.polynomial 28,[240, 238, 11],⟨areaIndex (4,5,7),true,(57511/200000)⟩⟩, .regular ⟨.polynomial 65,[241, 18, 9],⟨areaIndex (4,5,9),true,(79703/200000)⟩⟩,
   .regular ⟨.polynomial 30,[28],⟨areaIndex (4,5,9),false,(341999/500000)⟩⟩, .support 31 ⟨areaIndex (2,5,9), areaIndex (0,5,9), areaIndex (0,2,9), (1023/1000)⟩ [29, 235] ⟨areaIndex (0,2,9),true,(11483/100000)⟩,
   .support 33 ⟨areaIndex (4,5,7), areaIndex (0,4,5), areaIndex (0,4,7), (1023/1000)⟩ [3, 237] ⟨areaIndex (0,4,7),true,(128109/1000000)⟩, .regular ⟨.polynomial 37,[10],⟨areaIndex (0,2,5),true,(169007/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(169007/500000)⟩, ⟨areaIndex (0,4,7),true,(128109/1000000)⟩, ⟨areaIndex (0,2,9),true,(11483/100000)⟩,
   ⟨areaIndex (4,5,9),false,(341999/500000)⟩, ⟨areaIndex (4,5,9),true,(79703/200000)⟩, ⟨areaIndex (4,5,7),true,(57511/200000)⟩,
   ⟨areaIndex (3,4,5),true,(75011/250000)⟩, ⟨areaIndex (2,5,8),true,(57511/200000)⟩, ⟨areaIndex (1,5,9),true,(17191/40000)⟩,
   ⟨areaIndex (1,4,5),true,(110477/250000)⟩, ⟨areaIndex (0,4,9),true,(462953/1000000)⟩, ⟨areaIndex (0,4,5),true,(169007/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 38,[6],⟨areaIndex (2,3,5),false,(174989/250000)⟩⟩, .regular ⟨.polynomial 39,[23],⟨areaIndex (2,4,5),false,(208537/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[243, 17, 50, 278, 284, 28, 10],⟨areaIndex (1,7,9),true,(20237/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[244, 18, 51, 279, 5, 260, 35],⟨areaIndex (2,7,9),true,(16301/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[46, 53, 51, 280, 292, 33, 39],⟨areaIndex (1,2,7),true,(154249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[244, 251, 26, 277, 51, 269, 25],⟨areaIndex (1,7,8),true,(27067/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[245, 252, 27, 278, 6, 4],⟨areaIndex (2,5,8),false,(50521/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[246, 253, 28, 279, 48, 13],⟨areaIndex (3,4,8),true,(22841/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[247, 254, 29, 280, 35, 257, 33],⟨areaIndex (3,8,9),true,(133479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[248, 255, 30, 281, 19, 13],⟨areaIndex (4,8,9),true,(141239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[248, 253, 28, 58, 51, 16, 259],⟨areaIndex (3,4,7),true,(177351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[249, 254, 29, 59, 50, 259, 2],⟨areaIndex (3,7,8),true,(28747/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(28747/200000)⟩, ⟨areaIndex (3,4,7),true,(177351/1000000)⟩, ⟨areaIndex (4,8,9),true,(141239/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(133479/1000000)⟩, ⟨areaIndex (3,4,8),true,(22841/200000)⟩, ⟨areaIndex (2,5,8),false,(50521/100000)⟩,
   ⟨areaIndex (1,7,8),true,(27067/250000)⟩, ⟨areaIndex (1,2,7),true,(154249/1000000)⟩, ⟨areaIndex (2,7,9),true,(16301/125000)⟩,
   ⟨areaIndex (1,7,9),true,(20237/125000)⟩, ⟨areaIndex (2,4,5),false,(208537/250000)⟩, ⟨areaIndex (2,3,5),false,(174989/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[248, 1, 276, 25, 297, 24, 23],⟨areaIndex (0,5,7),true,(180839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[249, 2, 277, 26, 58, 52, 285],⟨areaIndex (0,7,8),true,(68337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[12, 19, 269, 57, 302, 300, 299],⟨areaIndex (0,1,7),true,(25257/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[13, 261, 22, 236, 303, 301, 300],⟨areaIndex (0,1,8),true,(117823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[14, 262, 23, 237, 16, 27],⟨areaIndex (0,5,8),true,(4819/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[10, 34, 269, 272, 273, 238],⟨areaIndex (2,4,7),true,(166579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,3, true⟩,[21, 32, 8, 264, 260, 259, 45],⟨areaIndex (0,3,8),false,(284377/500000)⟩⟩, .regular ⟨.polynomial 41,[295, 20, 8],⟨areaIndex (0,3,4),true,(19923/50000)⟩⟩,
   .regular ⟨.polynomial 42,[296, 7, 35],⟨areaIndex (0,3,5),true,(21991/50000)⟩⟩, .regular ⟨.polynomial 43,[297, 7, 9],⟨areaIndex (0,3,8),true,(373409/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[294, 5, 268],⟨areaIndex (0,4,5),true,(21263/62500)⟩⟩, .regular ⟨.polynomial 63,[24, 41, 42],⟨areaIndex (0,4,9),true,(18523/40000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(18523/40000)⟩, ⟨areaIndex (0,4,5),true,(21263/62500)⟩, ⟨areaIndex (0,3,8),true,(373409/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(21991/50000)⟩, ⟨areaIndex (0,3,4),true,(19923/50000)⟩, ⟨areaIndex (0,3,8),false,(284377/500000)⟩,
   ⟨areaIndex (2,4,7),true,(166579/1000000)⟩, ⟨areaIndex (0,5,8),true,(4819/31250)⟩, ⟨areaIndex (0,1,8),true,(117823/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(25257/250000)⟩, ⟨areaIndex (0,7,8),true,(68337/500000)⟩, ⟨areaIndex (0,5,7),true,(180839/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 44,[19, 288, 6],⟨areaIndex (1,2,4),true,(103457/250000)⟩⟩, .regular ⟨.polynomial 45,[20, 19, 277],⟨areaIndex (1,2,8),true,(355517/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[39, 290, 15],⟨areaIndex (1,3,4),true,(387773/1000000)⟩⟩, .regular ⟨.polynomial 47,[47, 24, 270],⟨areaIndex (1,5,9),true,(108261/250000)⟩⟩,
   .regular ⟨.polynomial 48,[283, 24, 271],⟨areaIndex (2,5,9),true,(39551/125000)⟩⟩, .regular ⟨.polynomial 49,[21, 277, 275],⟨areaIndex (3,4,5),true,(60041/200000)⟩⟩,
   .regular ⟨.polynomial 66,[276, 20, 44],⟨areaIndex (4,5,9),true,(99939/250000)⟩⟩, .regular ⟨.polynomial 67,[311, 286, 31, 13, 29],⟨areaIndex (0,2,7),true,(66779/500000)⟩⟩,
   .regular ⟨.polynomial 50,[7, 289, 300, 54, 230],⟨areaIndex (1,2,3),true,(176177/1000000)⟩⟩, .regular ⟨.polynomial 51,[55, 4, 290, 289, 32],⟨areaIndex (2,4,9),true,(8359/50000)⟩⟩,
   .regular ⟨.polynomial 3,[315, 283, 14, 291, 222],⟨areaIndex (0,3,9),true,(211069/1000000)⟩⟩, .regular ⟨.polynomial 52,[2, 284, 8, 292, 223],⟨areaIndex (1,3,9),true,(42849/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(42849/250000)⟩, ⟨areaIndex (0,3,9),true,(211069/1000000)⟩, ⟨areaIndex (2,4,9),true,(8359/50000)⟩,
   ⟨areaIndex (1,2,3),true,(176177/1000000)⟩, ⟨areaIndex (0,2,7),true,(66779/500000)⟩, ⟨areaIndex (4,5,9),true,(99939/250000)⟩,
   ⟨areaIndex (3,4,5),true,(60041/200000)⟩, ⟨areaIndex (2,5,9),true,(39551/125000)⟩, ⟨areaIndex (1,5,9),true,(108261/250000)⟩,
   ⟨areaIndex (1,3,4),true,(387773/1000000)⟩, ⟨areaIndex (1,2,8),true,(355517/1000000)⟩, ⟨areaIndex (1,2,4),true,(103457/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 4,[294, 285, 293, 6, 224],⟨areaIndex (3,5,9),true,(5569/25000)⟩⟩, .regular ⟨.polynomial 53,[17, 283, 309, 7, 276],⟨areaIndex (3,4,8),true,(114547/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[310, 7, 14, 284, 277],⟨areaIndex (4,8,9),true,(70731/500000)⟩⟩, .regular ⟨.polynomial 54,[295, 288, 5, 9, 42],⟨areaIndex (2,3,4),true,(83867/500000)⟩⟩,
   .regular ⟨.polynomial 55,[40, 286, 17, 47, 38],⟨areaIndex (0,5,8),true,(30993/200000)⟩⟩, .regular ⟨.polynomial 10,[50, 317, 46, 328, 305, 20, 283],⟨areaIndex (1,5,7),true,(178863/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[47, 7, 285, 22, 11, 318, 283],⟨areaIndex (4,7,9),true,(207181/1000000)⟩⟩, .regular ⟨.polynomial 57,[292, 11, 9, 319, 300, 44, 231],⟨areaIndex (0,7,9),true,(26067/200000)⟩⟩,
   .regular ⟨.polynomial 13,[299, 60, 296, 53, 51, 308, 281],⟨areaIndex (5,7,8),true,(50821/500000)⟩⟩, .regular ⟨.polynomial 15,[332, 291, 312, 317, 330, 7, 286],⟨areaIndex (1,4,8),true,(106841/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 289, 295, 301, 303, 51, 244],⟨areaIndex (3,5,7),true,(41659/250000)⟩⟩, .regular ⟨.polynomial 58,[296, 54, 13, 295, 304, 293, 235],⟨areaIndex (5,8,9),true,(41617/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(41617/250000)⟩, ⟨areaIndex (3,5,7),true,(41659/250000)⟩, ⟨areaIndex (1,4,8),true,(106841/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(50821/500000)⟩, ⟨areaIndex (0,7,9),true,(26067/200000)⟩, ⟨areaIndex (4,7,9),true,(207181/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(178863/1000000)⟩, ⟨areaIndex (0,5,8),true,(30993/200000)⟩, ⟨areaIndex (2,3,4),true,(83867/500000)⟩,
   ⟨areaIndex (4,8,9),true,(70731/500000)⟩, ⟨areaIndex (3,4,8),true,(114547/1000000)⟩, ⟨areaIndex (3,5,9),true,(5569/25000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 59,[335, 291, 324, 20, 33, 11, 286],⟨areaIndex (1,3,7),true,(118203/1000000)⟩⟩, .regular ⟨.polynomial 20,[325, 36, 2],⟨areaIndex (0,3,5),true,(17619/40000)⟩⟩,
   .regular ⟨.polynomial 21,[322, 9, 296],⟨areaIndex (0,4,5),true,(68193/200000)⟩⟩, .regular ⟨.polynomial 60,[52, 7, 8],⟨areaIndex (0,4,9),true,(149/320)⟩⟩,
   .regular ⟨.polynomial 24,[6, 314, 298],⟨areaIndex (1,4,5),true,(22099/50000)⟩⟩, .regular ⟨.polynomial 25,[11, 50, 296],⟨areaIndex (1,5,9),true,(433759/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[309, 306, 9],⟨areaIndex (2,5,8),true,(143821/500000)⟩⟩, .regular ⟨.polynomial 62,[17, 303, 301],⟨areaIndex (3,4,5),true,(300547/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[302, 300, 11],⟨areaIndex (4,5,7),true,(143821/500000)⟩⟩, .regular ⟨.polynomial 65,[303, 18, 9],⟨areaIndex (4,5,9),true,(40093/100000)⟩⟩,
   .regular ⟨.polynomial 30,[29],⟨areaIndex (4,5,9),false,(85449/125000)⟩⟩, .support 31 ⟨areaIndex (2,5,9), areaIndex (0,5,9), areaIndex (0,2,9), (1023/1000)⟩ [30, 297] ⟨areaIndex (0,2,9),true,(57489/500000)⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(57489/500000)⟩, ⟨areaIndex (4,5,9),false,(85449/125000)⟩, ⟨areaIndex (4,5,9),true,(40093/100000)⟩,
   ⟨areaIndex (4,5,7),true,(143821/500000)⟩, ⟨areaIndex (3,4,5),true,(300547/1000000)⟩, ⟨areaIndex (2,5,8),true,(143821/500000)⟩,
   ⟨areaIndex (1,5,9),true,(433759/1000000)⟩, ⟨areaIndex (1,4,5),true,(22099/50000)⟩, ⟨areaIndex (0,4,9),true,(149/320)⟩,
   ⟨areaIndex (0,4,5),true,(68193/200000)⟩, ⟨areaIndex (0,3,5),true,(17619/40000)⟩, ⟨areaIndex (1,3,7),true,(118203/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.support 33 ⟨areaIndex (4,5,7), areaIndex (0,4,5), areaIndex (0,4,7), (1023/1000)⟩ [3, 299] ⟨areaIndex (0,4,7),true,(32037/250000)⟩, .regular ⟨.polynomial 37,[10],⟨areaIndex (0,2,5),true,(68193/200000)⟩⟩,
   .regular ⟨.polynomial 38,[6],⟨areaIndex (2,3,5),false,(699453/1000000)⟩⟩, .regular ⟨.polynomial 39,[23],⟨areaIndex (2,4,5),false,(416133/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[305, 17, 51, 340, 346, 28, 10],⟨areaIndex (1,7,9),true,(163429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[306, 18, 52, 341, 5, 322, 36],⟨areaIndex (2,7,9),true,(65263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[47, 54, 52, 342, 354, 33, 40],⟨areaIndex (1,2,7),true,(155913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[306, 313, 26, 339, 52, 331, 25],⟨areaIndex (1,7,8),true,(108393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[307, 314, 27, 340, 6, 4],⟨areaIndex (2,5,8),false,(251731/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[308, 315, 28, 341, 49, 13],⟨areaIndex (3,4,8),true,(114603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[309, 316, 29, 342, 35, 319, 33],⟨areaIndex (3,8,9),true,(2088/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[310, 317, 30, 343, 19, 13],⟨areaIndex (4,8,9),true,(142073/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(142073/1000000)⟩, ⟨areaIndex (3,8,9),true,(2088/15625)⟩, ⟨areaIndex (3,4,8),true,(114603/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(251731/500000)⟩, ⟨areaIndex (1,7,8),true,(108393/1000000)⟩, ⟨areaIndex (1,2,7),true,(155913/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(65263/500000)⟩, ⟨areaIndex (1,7,9),true,(163429/1000000)⟩, ⟨areaIndex (2,4,5),false,(416133/500000)⟩,
   ⟨areaIndex (2,3,5),false,(699453/1000000)⟩, ⟨areaIndex (0,2,5),true,(68193/200000)⟩, ⟨areaIndex (0,4,7),true,(32037/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[310, 315, 28, 59, 52, 16, 321],⟨areaIndex (3,4,7),true,(44539/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[311, 316, 29, 60, 51, 321, 2],⟨areaIndex (3,7,8),true,(5773/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[310, 1, 338, 25, 359, 24, 23],⟨areaIndex (0,5,7),true,(36419/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[311, 2, 339, 26, 59, 53, 347],⟨areaIndex (0,7,8),true,(17137/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[12, 19, 331, 58, 364, 362, 361],⟨areaIndex (0,1,7),true,(50523/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[13, 323, 22, 298, 365, 363, 362],⟨areaIndex (0,1,8),true,(117887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[14, 324, 23, 299, 16, 27],⟨areaIndex (0,5,8),true,(77971/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[10, 34, 331, 334, 335, 300],⟨areaIndex (2,4,7),true,(83579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,3, true⟩,[21, 32, 8, 326, 322, 321, 45],⟨areaIndex (0,3,8),false,(56853/100000)⟩⟩, .regular ⟨.polynomial 41,[357, 20, 8],⟨areaIndex (0,3,4),true,(49913/125000)⟩⟩,
   .regular ⟨.polynomial 42,[358, 7, 35],⟨areaIndex (0,3,5),true,(441731/1000000)⟩⟩, .regular ⟨.polynomial 43,[359, 7, 9],⟨areaIndex (0,3,8),true,(374421/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(374421/1000000)⟩, ⟨areaIndex (0,3,5),true,(441731/1000000)⟩, ⟨areaIndex (0,3,4),true,(49913/125000)⟩,
   ⟨areaIndex (0,3,8),false,(56853/100000)⟩, ⟨areaIndex (2,4,7),true,(83579/500000)⟩, ⟨areaIndex (0,5,8),true,(77971/500000)⟩,
   ⟨areaIndex (0,1,8),true,(117887/1000000)⟩, ⟨areaIndex (0,1,7),true,(50523/500000)⟩, ⟨areaIndex (0,7,8),true,(17137/125000)⟩,
   ⟨areaIndex (0,5,7),true,(36419/200000)⟩, ⟨areaIndex (3,7,8),true,(5773/40000)⟩, ⟨areaIndex (3,4,7),true,(44539/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 0,[356, 5, 330],⟨areaIndex (0,4,5),true,(170971/500000)⟩⟩, .regular ⟨.polynomial 63,[24, 41, 42],⟨areaIndex (0,4,9),true,(7276/15625)⟩⟩,
   .regular ⟨.polynomial 44,[19, 350, 6],⟨areaIndex (1,2,4),true,(416071/1000000)⟩⟩, .regular ⟨.polynomial 45,[20, 19, 339],⟨areaIndex (1,2,8),true,(178653/500000)⟩⟩,
   .regular ⟨.polynomial 46,[39, 352, 15],⟨areaIndex (1,3,4),true,(389359/1000000)⟩⟩, .regular ⟨.polynomial 47,[47, 24, 332],⟨areaIndex (1,5,9),true,(108823/250000)⟩⟩,
   .regular ⟨.polynomial 48,[345, 24, 333],⟨areaIndex (2,5,9),true,(158263/500000)⟩⟩, .regular ⟨.polynomial 49,[21, 339, 337],⟨areaIndex (3,4,5),true,(300603/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[338, 20, 44],⟨areaIndex (4,5,9),true,(401541/1000000)⟩⟩, .regular ⟨.polynomial 67,[373, 348, 31, 13, 29],⟨areaIndex (0,2,7),true,(4209/31250)⟩⟩,
   .regular ⟨.polynomial 50,[7, 351, 362, 54, 292],⟨areaIndex (1,2,3),true,(17743/100000)⟩⟩, .regular ⟨.polynomial 51,[55, 4, 352, 351, 32],⟨areaIndex (2,4,9),true,(8409/50000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(8409/50000)⟩, ⟨areaIndex (1,2,3),true,(17743/100000)⟩, ⟨areaIndex (0,2,7),true,(4209/31250)⟩,
   ⟨areaIndex (4,5,9),true,(401541/1000000)⟩, ⟨areaIndex (3,4,5),true,(300603/1000000)⟩, ⟨areaIndex (2,5,9),true,(158263/500000)⟩,
   ⟨areaIndex (1,5,9),true,(108823/250000)⟩, ⟨areaIndex (1,3,4),true,(389359/1000000)⟩, ⟨areaIndex (1,2,8),true,(178653/500000)⟩,
   ⟨areaIndex (1,2,4),true,(416071/1000000)⟩, ⟨areaIndex (0,4,9),true,(7276/15625)⟩, ⟨areaIndex (0,4,5),true,(170971/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 3,[377, 345, 14, 353, 284],⟨areaIndex (0,3,9),true,(8453/40000)⟩⟩, .regular ⟨.polynomial 52,[2, 346, 8, 354, 285],⟨areaIndex (1,3,9),true,(172259/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[356, 347, 355, 6, 286],⟨areaIndex (3,5,9),true,(222881/1000000)⟩⟩, .regular ⟨.polynomial 53,[17, 345, 371, 7, 338],⟨areaIndex (3,4,8),true,(114751/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[372, 7, 14, 346, 339],⟨areaIndex (4,8,9),true,(142179/1000000)⟩⟩, .regular ⟨.polynomial 54,[357, 350, 5, 9, 42],⟨areaIndex (2,3,4),true,(168371/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[40, 348, 17, 47, 38],⟨areaIndex (0,5,8),true,(3907/25000)⟩⟩, .regular ⟨.polynomial 10,[50, 379, 46, 390, 367, 20, 345],⟨areaIndex (1,5,7),true,(22393/125000)⟩⟩,
   .regular ⟨.polynomial 56,[47, 7, 347, 22, 11, 380, 345],⟨areaIndex (4,7,9),true,(207697/1000000)⟩⟩, .regular ⟨.polynomial 57,[354, 11, 9, 381, 362, 44, 293],⟨areaIndex (0,7,9),true,(26199/200000)⟩⟩,
   .regular ⟨.polynomial 13,[361, 60, 358, 53, 51, 370, 343],⟨areaIndex (5,7,8),true,(10167/100000)⟩⟩, .regular ⟨.polynomial 15,[394, 353, 374, 379, 392, 7, 348],⟨areaIndex (1,4,8),true,(10687/100000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(10687/100000)⟩, ⟨areaIndex (5,7,8),true,(10167/100000)⟩, ⟨areaIndex (0,7,9),true,(26199/200000)⟩,
   ⟨areaIndex (4,7,9),true,(207697/1000000)⟩, ⟨areaIndex (1,5,7),true,(22393/125000)⟩, ⟨areaIndex (0,5,8),true,(3907/25000)⟩,
   ⟨areaIndex (2,3,4),true,(168371/1000000)⟩, ⟨areaIndex (4,8,9),true,(142179/1000000)⟩, ⟨areaIndex (3,4,8),true,(114751/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(222881/1000000)⟩, ⟨areaIndex (1,3,9),true,(172259/1000000)⟩, ⟨areaIndex (0,3,9),true,(8453/40000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 16,[6, 351, 357, 363, 365, 51, 306],⟨areaIndex (3,5,7),true,(20857/125000)⟩⟩, .regular ⟨.polynomial 58,[358, 54, 13, 357, 366, 355, 297],⟨areaIndex (5,8,9),true,(83399/500000)⟩⟩,
   .regular ⟨.polynomial 59,[397, 353, 386, 20, 33, 11, 348],⟨areaIndex (1,3,7),true,(118549/1000000)⟩⟩, .regular ⟨.polynomial 20,[387, 36, 2],⟨areaIndex (0,3,5),true,(441951/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[384, 9, 358],⟨areaIndex (0,4,5),true,(8557/25000)⟩⟩, .regular ⟨.polynomial 60,[52, 7, 8],⟨areaIndex (0,4,9),true,(11671/25000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 376, 360],⟨areaIndex (1,4,5),true,(442009/1000000)⟩⟩, .regular ⟨.polynomial 25,[11, 50, 358],⟨areaIndex (1,5,9),true,(435573/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[371, 368, 9],⟨areaIndex (2,5,8),true,(28767/100000)⟩⟩, .regular ⟨.polynomial 62,[17, 365, 363],⟨areaIndex (3,4,5),true,(300751/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[364, 362, 11],⟨areaIndex (4,5,7),true,(28767/100000)⟩⟩, .regular ⟨.polynomial 65,[365, 18, 9],⟨areaIndex (4,5,9),true,(401977/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(401977/1000000)⟩, ⟨areaIndex (4,5,7),true,(28767/100000)⟩, ⟨areaIndex (3,4,5),true,(300751/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(28767/100000)⟩, ⟨areaIndex (1,5,9),true,(435573/1000000)⟩, ⟨areaIndex (1,4,5),true,(442009/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(11671/25000)⟩, ⟨areaIndex (0,4,5),true,(8557/25000)⟩, ⟨areaIndex (0,3,5),true,(441951/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(118549/1000000)⟩, ⟨areaIndex (5,8,9),true,(83399/500000)⟩, ⟨areaIndex (3,5,7),true,(20857/125000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 30,[29],⟨areaIndex (4,5,9),false,(341737/500000)⟩⟩, .support 31 ⟨areaIndex (2,5,9), areaIndex (0,5,9), areaIndex (0,2,9), (1023/1000)⟩ [30, 359] ⟨areaIndex (0,2,9),true,(115021/1000000)⟩,
   .support 33 ⟨areaIndex (4,5,7), areaIndex (0,4,5), areaIndex (0,4,7), (1023/1000)⟩ [3, 361] ⟨areaIndex (0,4,7),true,(801/6250)⟩, .regular ⟨.polynomial 37,[10],⟨areaIndex (0,2,5),true,(8557/25000)⟩⟩,
   .regular ⟨.polynomial 38,[6],⟨areaIndex (2,3,5),false,(699249/1000000)⟩⟩, .regular ⟨.polynomial 39,[23],⟨areaIndex (2,4,5),false,(831629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[367, 17, 51, 402, 408, 28, 10],⟨areaIndex (1,7,9),true,(2051/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[368, 18, 52, 403, 5, 384, 36],⟨areaIndex (2,7,9),true,(130561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[47, 54, 52, 404, 416, 33, 40],⟨areaIndex (1,2,7),true,(78297/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[368, 375, 26, 401, 52, 393, 25],⟨areaIndex (1,7,8),true,(54221/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[369, 376, 27, 402, 6, 4],⟨areaIndex (2,5,8),false,(251409/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[370, 377, 28, 403, 49, 13],⟨areaIndex (3,4,8),true,(4591/40000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(4591/40000)⟩, ⟨areaIndex (2,5,8),false,(251409/500000)⟩, ⟨areaIndex (1,7,8),true,(54221/500000)⟩,
   ⟨areaIndex (1,2,7),true,(78297/500000)⟩, ⟨areaIndex (2,7,9),true,(130561/1000000)⟩, ⟨areaIndex (1,7,9),true,(2051/12500)⟩,
   ⟨areaIndex (2,4,5),false,(831629/1000000)⟩, ⟨areaIndex (2,3,5),false,(699249/1000000)⟩, ⟨areaIndex (0,2,5),true,(8557/25000)⟩,
   ⟨areaIndex (0,4,7),true,(801/6250)⟩, ⟨areaIndex (0,2,9),true,(115021/1000000)⟩, ⟨areaIndex (4,5,9),false,(341737/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[371, 378, 29, 404, 35, 381, 33],⟨areaIndex (3,8,9),true,(133693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[372, 379, 30, 405, 19, 13],⟨areaIndex (4,8,9),true,(35611/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[372, 377, 28, 59, 52, 16, 383],⟨areaIndex (3,4,7),true,(178527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[373, 378, 29, 60, 51, 383, 2],⟨areaIndex (3,7,8),true,(28913/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[372, 1, 400, 25, 421, 24, 23],⟨areaIndex (0,5,7),true,(182643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[373, 2, 401, 26, 59, 53, 409],⟨areaIndex (0,7,8),true,(68631/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[12, 19, 393, 58, 426, 424, 423],⟨areaIndex (0,1,7),true,(25263/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[13, 385, 22, 360, 427, 425, 424],⟨areaIndex (0,1,8),true,(117909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[14, 386, 23, 361, 16, 27],⟨areaIndex (0,5,8),true,(6267/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[10, 34, 393, 396, 397, 362],⟨areaIndex (2,4,7),true,(41843/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,3, true⟩,[21, 32, 8, 388, 384, 383, 45],⟨areaIndex (0,3,8),false,(568443/1000000)⟩⟩, .regular ⟨.polynomial 41,[419, 20, 8],⟨areaIndex (0,3,4),true,(399687/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(399687/1000000)⟩, ⟨areaIndex (0,3,8),false,(568443/1000000)⟩, ⟨areaIndex (2,4,7),true,(41843/250000)⟩,
   ⟨areaIndex (0,5,8),true,(6267/40000)⟩, ⟨areaIndex (0,1,8),true,(117909/1000000)⟩, ⟨areaIndex (0,1,7),true,(25263/250000)⟩,
   ⟨areaIndex (0,7,8),true,(68631/500000)⟩, ⟨areaIndex (0,5,7),true,(182643/1000000)⟩, ⟨areaIndex (3,7,8),true,(28913/200000)⟩,
   ⟨areaIndex (3,4,7),true,(178527/1000000)⟩, ⟨areaIndex (4,8,9),true,(35611/250000)⟩, ⟨areaIndex (3,8,9),true,(133693/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 42,[420, 7, 35],⟨areaIndex (0,3,5),true,(442499/1000000)⟩⟩, .regular ⟨.polynomial 43,[421, 7, 9],⟨areaIndex (0,3,8),true,(374827/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[418, 5, 392],⟨areaIndex (0,4,5),true,(13707/40000)⟩⟩, .regular ⟨.polynomial 63,[24, 41, 42],⟨areaIndex (0,4,9),true,(116713/250000)⟩⟩,
   .regular ⟨.polynomial 44,[19, 412, 6],⟨areaIndex (1,2,4),true,(208483/500000)⟩⟩, .regular ⟨.polynomial 45,[20, 19, 401],⟨areaIndex (1,2,8),true,(89509/250000)⟩⟩,
   .regular ⟨.polynomial 46,[39, 414, 15],⟨areaIndex (1,3,4),true,(97519/250000)⟩⟩, .regular ⟨.polynomial 47,[47, 24, 394],⟨areaIndex (1,5,9),true,(6816/15625)⟩⟩,
   .regular ⟨.polynomial 48,[407, 24, 395],⟨areaIndex (2,5,9),true,(316561/1000000)⟩⟩, .regular ⟨.polynomial 49,[21, 401, 399],⟨areaIndex (3,4,5),true,(12031/40000)⟩⟩,
   .regular ⟨.polynomial 66,[400, 20, 44],⟨areaIndex (4,5,9),true,(201121/500000)⟩⟩, .regular ⟨.polynomial 67,[435, 410, 31, 13, 29],⟨areaIndex (0,2,7),true,(16893/125000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(16893/125000)⟩, ⟨areaIndex (4,5,9),true,(201121/500000)⟩, ⟨areaIndex (3,4,5),true,(12031/40000)⟩,
   ⟨areaIndex (2,5,9),true,(316561/1000000)⟩, ⟨areaIndex (1,5,9),true,(6816/15625)⟩, ⟨areaIndex (1,3,4),true,(97519/250000)⟩,
   ⟨areaIndex (1,2,8),true,(89509/250000)⟩, ⟨areaIndex (1,2,4),true,(208483/500000)⟩, ⟨areaIndex (0,4,9),true,(116713/250000)⟩,
   ⟨areaIndex (0,4,5),true,(13707/40000)⟩, ⟨areaIndex (0,3,8),true,(374827/1000000)⟩, ⟨areaIndex (0,3,5),true,(442499/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 50,[7, 413, 424, 54, 354],⟨areaIndex (1,2,3),true,(22237/125000)⟩⟩, .regular ⟨.polynomial 51,[55, 4, 414, 413, 32],⟨areaIndex (2,4,9),true,(84263/500000)⟩⟩,
   .regular ⟨.polynomial 3,[439, 407, 14, 415, 346],⟨areaIndex (0,3,9),true,(105721/500000)⟩⟩, .regular ⟨.polynomial 52,[2, 408, 8, 416, 347],⟨areaIndex (1,3,9),true,(86309/500000)⟩⟩,
   .regular ⟨.polynomial 4,[418, 409, 417, 6, 348],⟨areaIndex (3,5,9),true,(222933/1000000)⟩⟩, .regular ⟨.polynomial 53,[17, 407, 433, 7, 400],⟨areaIndex (3,4,8),true,(57421/500000)⟩⟩,
   .regular ⟨.polynomial 64,[434, 7, 14, 408, 401],⟨areaIndex (4,8,9),true,(142489/1000000)⟩⟩, .regular ⟨.polynomial 54,[419, 412, 5, 9, 42],⟨areaIndex (2,3,4),true,(33719/200000)⟩⟩,
   .regular ⟨.polynomial 55,[40, 410, 17, 47, 38],⟨areaIndex (0,5,8),true,(156811/1000000)⟩⟩, .regular ⟨.polynomial 10,[50, 441, 46, 452, 429, 20, 407],⟨areaIndex (1,5,7),true,(35851/200000)⟩⟩,
   .regular ⟨.polynomial 56,[47, 7, 409, 22, 11, 442, 407],⟨areaIndex (4,7,9),true,(207913/1000000)⟩⟩, .regular ⟨.polynomial 57,[416, 11, 9, 443, 424, 44, 355],⟨areaIndex (0,7,9),true,(65621/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(65621/500000)⟩, ⟨areaIndex (4,7,9),true,(207913/1000000)⟩, ⟨areaIndex (1,5,7),true,(35851/200000)⟩,
   ⟨areaIndex (0,5,8),true,(156811/1000000)⟩, ⟨areaIndex (2,3,4),true,(33719/200000)⟩, ⟨areaIndex (4,8,9),true,(142489/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(57421/500000)⟩, ⟨areaIndex (3,5,9),true,(222933/1000000)⟩, ⟨areaIndex (1,3,9),true,(86309/500000)⟩,
   ⟨areaIndex (0,3,9),true,(105721/500000)⟩, ⟨areaIndex (2,4,9),true,(84263/500000)⟩, ⟨areaIndex (1,2,3),true,(22237/125000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 13,[423, 60, 420, 53, 51, 432, 405],⟨areaIndex (5,7,8),true,(101681/1000000)⟩⟩, .regular ⟨.polynomial 15,[456, 415, 436, 441, 454, 7, 410],⟨areaIndex (1,4,8),true,(106883/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 413, 419, 425, 427, 51, 368],⟨areaIndex (3,5,7),true,(166933/1000000)⟩⟩, .regular ⟨.polynomial 58,[420, 54, 13, 419, 428, 417, 359],⟨areaIndex (5,8,9),true,(2608/15625)⟩⟩,
   .regular ⟨.polynomial 59,[459, 415, 448, 20, 33, 11, 410],⟨areaIndex (1,3,7),true,(29673/250000)⟩⟩, .regular ⟨.polynomial 20,[449, 36, 2],⟨areaIndex (0,3,5),true,(27661/62500)⟩⟩,
   .regular ⟨.polynomial 21,[446, 9, 420],⟨areaIndex (0,4,5),true,(342811/1000000)⟩⟩, .regular ⟨.polynomial 60,[52, 7, 8],⟨areaIndex (0,4,9),true,(93463/200000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 438, 422],⟨areaIndex (1,4,5),true,(221011/500000)⟩⟩, .regular ⟨.polynomial 25,[11, 50, 420],⟨areaIndex (1,5,9),true,(87267/200000)⟩⟩,
   .regular ⟨.polynomial 26,[433, 430, 9],⟨areaIndex (2,5,8),true,(287681/1000000)⟩⟩, .regular ⟨.polynomial 62,[17, 427, 425],⟨areaIndex (3,4,5),true,(150421/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(150421/500000)⟩, ⟨areaIndex (2,5,8),true,(287681/1000000)⟩, ⟨areaIndex (1,5,9),true,(87267/200000)⟩,
   ⟨areaIndex (1,4,5),true,(221011/500000)⟩, ⟨areaIndex (0,4,9),true,(93463/200000)⟩, ⟨areaIndex (0,4,5),true,(342811/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(27661/62500)⟩, ⟨areaIndex (1,3,7),true,(29673/250000)⟩, ⟨areaIndex (5,8,9),true,(2608/15625)⟩,
   ⟨areaIndex (3,5,7),true,(166933/1000000)⟩, ⟨areaIndex (1,4,8),true,(106883/1000000)⟩, ⟨areaIndex (5,7,8),true,(101681/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 28,[426, 424, 11],⟨areaIndex (4,5,7),true,(287681/1000000)⟩⟩, .regular ⟨.polynomial 65,[427, 18, 9],⟨areaIndex (4,5,9),true,(402401/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[29],⟨areaIndex (4,5,9),false,(683439/1000000)⟩⟩, .support 31 ⟨areaIndex (2,5,9), areaIndex (0,5,9), areaIndex (0,2,9), (1023/1000)⟩ [30, 421] ⟨areaIndex (0,2,9),true,(115033/1000000)⟩,
   .support 33 ⟨areaIndex (4,5,7), areaIndex (0,4,5), areaIndex (0,4,7), (1023/1000)⟩ [3, 423] ⟨areaIndex (0,4,7),true,(25633/200000)⟩, .regular ⟨.polynomial 37,[10],⟨areaIndex (0,2,5),true,(342811/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[6],⟨areaIndex (2,3,5),false,(349579/500000)⟩⟩, .regular ⟨.polynomial 39,[23],⟨areaIndex (2,4,5),false,(166281/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[429, 17, 51, 464, 470, 28, 10],⟨areaIndex (1,7,9),true,(164357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[430, 18, 52, 465, 5, 446, 36],⟨areaIndex (2,7,9),true,(32643/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[47, 54, 52, 466, 478, 33, 40],⟨areaIndex (1,2,7),true,(156861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[430, 437, 26, 463, 52, 455, 25],⟨areaIndex (1,7,8),true,(108461/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(108461/1000000)⟩, ⟨areaIndex (1,2,7),true,(156861/1000000)⟩, ⟨areaIndex (2,7,9),true,(32643/250000)⟩,
   ⟨areaIndex (1,7,9),true,(164357/1000000)⟩, ⟨areaIndex (2,4,5),false,(166281/200000)⟩, ⟨areaIndex (2,3,5),false,(349579/500000)⟩,
   ⟨areaIndex (0,2,5),true,(342811/1000000)⟩, ⟨areaIndex (0,4,7),true,(25633/200000)⟩, ⟨areaIndex (0,2,9),true,(115033/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(683439/1000000)⟩, ⟨areaIndex (4,5,9),true,(402401/1000000)⟩, ⟨areaIndex (4,5,7),true,(287681/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[431, 438, 27, 464, 6, 4],⟨areaIndex (2,5,8),false,(25129/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[432, 439, 28, 465, 49, 13],⟨areaIndex (3,4,8),true,(28713/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[433, 440, 29, 466, 35, 443, 33],⟨areaIndex (3,8,9),true,(133721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[434, 441, 30, 467, 19, 13],⟨areaIndex (4,8,9),true,(142591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[434, 439, 28, 59, 52, 16, 445],⟨areaIndex (3,4,7),true,(178679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[435, 440, 29, 60, 51, 445, 2],⟨areaIndex (3,7,8),true,(28933/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[434, 1, 462, 25, 483, 24, 23],⟨areaIndex (0,5,7),true,(182869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[435, 2, 463, 26, 59, 53, 471],⟨areaIndex (0,7,8),true,(137327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[12, 19, 455, 58, 488, 486, 485],⟨areaIndex (0,1,7),true,(50527/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[13, 447, 22, 422, 489, 487, 486],⟨areaIndex (0,1,8),true,(29479/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[14, 448, 23, 423, 16, 27],⟨areaIndex (0,5,8),true,(31393/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[10, 34, 455, 458, 459, 424],⟨areaIndex (2,4,7),true,(167451/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(167451/1000000)⟩, ⟨areaIndex (0,5,8),true,(31393/200000)⟩, ⟨areaIndex (0,1,8),true,(29479/250000)⟩,
   ⟨areaIndex (0,1,7),true,(50527/500000)⟩, ⟨areaIndex (0,7,8),true,(137327/1000000)⟩, ⟨areaIndex (0,5,7),true,(182869/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(28933/200000)⟩, ⟨areaIndex (3,4,7),true,(178679/1000000)⟩, ⟨areaIndex (4,8,9),true,(142591/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(133721/1000000)⟩, ⟨areaIndex (3,4,8),true,(28713/250000)⟩, ⟨areaIndex (2,5,8),false,(25129/50000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,3, true⟩,[21, 32, 8, 450, 446, 445, 45],⟨areaIndex (0,3,8),false,(568409/1000000)⟩⟩, .regular ⟨.polynomial 41,[481, 20, 8],⟨areaIndex (0,3,4),true,(99961/250000)⟩⟩,
   .regular ⟨.polynomial 42,[482, 7, 35],⟨areaIndex (0,3,5),true,(221401/500000)⟩⟩, .regular ⟨.polynomial 43,[483, 7, 9],⟨areaIndex (0,3,8),true,(23437/62500)⟩⟩,
   .regular ⟨.polynomial 0,[480, 5, 454],⟨areaIndex (0,4,5),true,(68593/200000)⟩⟩, .regular ⟨.polynomial 63,[24, 41, 42],⟨areaIndex (0,4,9),true,(11683/25000)⟩⟩,
   .regular ⟨.polynomial 44,[19, 474, 6],⟨areaIndex (1,2,4),true,(13041/31250)⟩⟩, .regular ⟨.polynomial 45,[20, 19, 463],⟨areaIndex (1,2,8),true,(179161/500000)⟩⟩,
   .regular ⟨.polynomial 46,[39, 476, 15],⟨areaIndex (1,3,4),true,(390371/1000000)⟩⟩, .regular ⟨.polynomial 47,[47, 24, 456],⟨areaIndex (1,5,9),true,(109153/250000)⟩⟩,
   .regular ⟨.polynomial 48,[469, 24, 457],⟨areaIndex (2,5,9),true,(79143/250000)⟩⟩, .regular ⟨.polynomial 49,[21, 463, 461],⟨areaIndex (3,4,5),true,(75213/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(75213/250000)⟩, ⟨areaIndex (2,5,9),true,(79143/250000)⟩, ⟨areaIndex (1,5,9),true,(109153/250000)⟩,
   ⟨areaIndex (1,3,4),true,(390371/1000000)⟩, ⟨areaIndex (1,2,8),true,(179161/500000)⟩, ⟨areaIndex (1,2,4),true,(13041/31250)⟩,
   ⟨areaIndex (0,4,9),true,(11683/25000)⟩, ⟨areaIndex (0,4,5),true,(68593/200000)⟩, ⟨areaIndex (0,3,8),true,(23437/62500)⟩,
   ⟨areaIndex (0,3,5),true,(221401/500000)⟩, ⟨areaIndex (0,3,4),true,(99961/250000)⟩, ⟨areaIndex (0,3,8),false,(568409/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 66,[462, 20, 44],⟨areaIndex (4,5,9),true,(402503/1000000)⟩⟩, .regular ⟨.polynomial 67,[497, 472, 31, 13, 29],⟨areaIndex (0,2,7),true,(3383/25000)⟩⟩,
   .regular ⟨.polynomial 50,[7, 475, 486, 54, 416],⟨areaIndex (1,2,3),true,(178069/1000000)⟩⟩, .regular ⟨.polynomial 51,[55, 4, 476, 475, 32],⟨areaIndex (2,4,9),true,(42163/250000)⟩⟩,
   .regular ⟨.polynomial 3,[501, 469, 14, 477, 408],⟨areaIndex (0,3,9),true,(21149/100000)⟩⟩, .regular ⟨.polynomial 52,[2, 470, 8, 478, 409],⟨areaIndex (1,3,9),true,(172761/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[480, 471, 479, 6, 410],⟨areaIndex (3,5,9),true,(222957/1000000)⟩⟩, .regular ⟨.polynomial 53,[17, 469, 495, 7, 462],⟨areaIndex (3,4,8),true,(359/3125)⟩⟩,
   .regular ⟨.polynomial 64,[496, 7, 14, 470, 463],⟨areaIndex (4,8,9),true,(142609/1000000)⟩⟩, .regular ⟨.polynomial 54,[481, 474, 5, 9, 42],⟨areaIndex (2,3,4),true,(84339/500000)⟩⟩,
   .regular ⟨.polynomial 55,[40, 472, 17, 47, 38],⟨areaIndex (0,5,8),true,(78509/500000)⟩⟩, .regular ⟨.polynomial 10,[50, 503, 46, 514, 491, 20, 469],⟨areaIndex (1,5,7),true,(179299/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(179299/1000000)⟩, ⟨areaIndex (0,5,8),true,(78509/500000)⟩, ⟨areaIndex (2,3,4),true,(84339/500000)⟩,
   ⟨areaIndex (4,8,9),true,(142609/1000000)⟩, ⟨areaIndex (3,4,8),true,(359/3125)⟩, ⟨areaIndex (3,5,9),true,(222957/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(172761/1000000)⟩, ⟨areaIndex (0,3,9),true,(21149/100000)⟩, ⟨areaIndex (2,4,9),true,(42163/250000)⟩,
   ⟨areaIndex (1,2,3),true,(178069/1000000)⟩, ⟨areaIndex (0,2,7),true,(3383/25000)⟩, ⟨areaIndex (4,5,9),true,(402503/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 56,[47, 7, 471, 22, 11, 504, 469],⟨areaIndex (4,7,9),true,(207997/1000000)⟩⟩, .regular ⟨.polynomial 57,[478, 11, 9, 505, 486, 44, 417],⟨areaIndex (0,7,9),true,(26267/200000)⟩⟩,
   .regular ⟨.polynomial 13,[485, 60, 482, 53, 51, 494, 467],⟨areaIndex (5,7,8),true,(20337/200000)⟩⟩, .regular ⟨.polynomial 15,[518, 477, 498, 503, 516, 7, 472],⟨areaIndex (1,4,8),true,(13361/125000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 475, 481, 487, 489, 51, 430],⟨areaIndex (3,5,7),true,(83481/500000)⟩⟩, .regular ⟨.polynomial 58,[482, 54, 13, 481, 490, 479, 421],⟨areaIndex (5,8,9),true,(83477/500000)⟩⟩,
   .regular ⟨.polynomial 59,[521, 477, 510, 20, 33, 11, 472],⟨areaIndex (1,3,7),true,(3711/31250)⟩⟩, .regular ⟨.polynomial 20,[511, 36, 2],⟨areaIndex (0,3,5),true,(442831/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[508, 9, 482],⟨areaIndex (0,4,5),true,(171509/500000)⟩⟩, .regular ⟨.polynomial 60,[52, 7, 8],⟨areaIndex (0,4,9),true,(467497/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 500, 484],⟨areaIndex (1,4,5),true,(442027/1000000)⟩⟩, .regular ⟨.polynomial 25,[11, 50, 482],⟨areaIndex (1,5,9),true,(27291/62500)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(27291/62500)⟩, ⟨areaIndex (1,4,5),true,(442027/1000000)⟩, ⟨areaIndex (0,4,9),true,(467497/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(171509/500000)⟩, ⟨areaIndex (0,3,5),true,(442831/1000000)⟩, ⟨areaIndex (1,3,7),true,(3711/31250)⟩,
   ⟨areaIndex (5,8,9),true,(83477/500000)⟩, ⟨areaIndex (3,5,7),true,(83481/500000)⟩, ⟨areaIndex (1,4,8),true,(13361/125000)⟩,
   ⟨areaIndex (5,7,8),true,(20337/200000)⟩, ⟨areaIndex (0,7,9),true,(26267/200000)⟩, ⟨areaIndex (4,7,9),true,(207997/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 26,[495, 492, 9],⟨areaIndex (2,5,8),true,(57537/200000)⟩⟩, .regular ⟨.polynomial 62,[17, 489, 487],⟨areaIndex (3,4,5),true,(3761/12500)⟩⟩,
   .regular ⟨.polynomial 28,[488, 486, 11],⟨areaIndex (4,5,7),true,(57537/200000)⟩⟩, .regular ⟨.polynomial 65,[489, 18, 9],⟨areaIndex (4,5,9),true,(402563/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[29],⟨areaIndex (4,5,9),false,(170857/250000)⟩⟩, .support 31 ⟨areaIndex (2,5,9), areaIndex (0,5,9), areaIndex (0,2,9), (1023/1000)⟩ [30, 483] ⟨areaIndex (0,2,9),true,(115037/1000000)⟩,
   .support 33 ⟨areaIndex (4,5,7), areaIndex (0,4,5), areaIndex (0,4,7), (1023/1000)⟩ [3, 485] ⟨areaIndex (0,4,7),true,(128167/1000000)⟩, .regular ⟨.polynomial 37,[10],⟨areaIndex (0,2,5),true,(171509/500000)⟩⟩,
   .regular ⟨.polynomial 38,[6],⟨areaIndex (2,3,5),false,(8739/12500)⟩⟩, .regular ⟨.polynomial 39,[23],⟨areaIndex (2,4,5),false,(415661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[491, 17, 51, 526, 532, 28, 10],⟨areaIndex (1,7,9),true,(16447/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[492, 18, 52, 527, 5, 508, 36],⟨areaIndex (2,7,9),true,(5223/40000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(5223/40000)⟩, ⟨areaIndex (1,7,9),true,(16447/100000)⟩, ⟨areaIndex (2,4,5),false,(415661/500000)⟩,
   ⟨areaIndex (2,3,5),false,(8739/12500)⟩, ⟨areaIndex (0,2,5),true,(171509/500000)⟩, ⟨areaIndex (0,4,7),true,(128167/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(115037/1000000)⟩, ⟨areaIndex (4,5,9),false,(170857/250000)⟩, ⟨areaIndex (4,5,9),true,(402563/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(57537/200000)⟩, ⟨areaIndex (3,4,5),true,(3761/12500)⟩, ⟨areaIndex (2,5,8),true,(57537/200000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[47, 54, 52, 528, 540, 33, 40],⟨areaIndex (1,2,7),true,(156963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[492, 499, 26, 525, 52, 517, 25],⟨areaIndex (1,7,8),true,(108469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[493, 500, 27, 526, 6, 4],⟨areaIndex (2,5,8),false,(502491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[494, 501, 28, 527, 49, 13],⟨areaIndex (3,4,8),true,(28721/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[495, 502, 29, 528, 35, 505, 33],⟨areaIndex (3,8,9),true,(133733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[496, 503, 30, 529, 19, 13],⟨areaIndex (4,8,9),true,(142647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[496, 501, 28, 59, 52, 16, 507],⟨areaIndex (3,4,7),true,(178739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[497, 502, 29, 60, 51, 507, 2],⟨areaIndex (3,7,8),true,(72353/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[496, 1, 524, 25, 545, 24, 23],⟨areaIndex (0,5,7),true,(182961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[497, 2, 525, 26, 59, 53, 533],⟨areaIndex (0,7,8),true,(137353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[12, 19, 517, 58, 550, 548, 547],⟨areaIndex (0,1,7),true,(20211/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[13, 509, 22, 484, 15, 26],⟨areaIndex (0,5,8),true,(157077/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(157077/1000000)⟩, ⟨areaIndex (0,1,7),true,(20211/200000)⟩, ⟨areaIndex (0,7,8),true,(137353/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(182961/1000000)⟩, ⟨areaIndex (3,7,8),true,(72353/500000)⟩, ⟨areaIndex (3,4,7),true,(178739/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(142647/1000000)⟩, ⟨areaIndex (3,8,9),true,(133733/1000000)⟩, ⟨areaIndex (3,4,8),true,(28721/250000)⟩,
   ⟨areaIndex (2,5,8),false,(502491/1000000)⟩, ⟨areaIndex (1,7,8),true,(108469/1000000)⟩, ⟨areaIndex (1,2,7),true,(156963/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 33, 516, 519, 520, 485],⟨areaIndex (2,4,7),true,(167481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 34, 517, 520, 522, 42, 8],⟨areaIndex (3,7,9),true,(12459/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,3, true⟩,[21, 32, 8, 512, 508, 507, 45],⟨areaIndex (0,3,8),false,(142099/250000)⟩⟩, .regular ⟨.polynomial 41,[543, 20, 8],⟨areaIndex (0,3,4),true,(199953/500000)⟩⟩,
   .regular ⟨.polynomial 0,[540, 4, 514],⟨areaIndex (0,4,5),true,(343077/1000000)⟩⟩, .regular ⟨.polynomial 44,[16, 533, 4],⟨areaIndex (1,2,4),true,(104361/250000)⟩⟩,
   .regular ⟨.polynomial 45,[17, 16, 522],⟨areaIndex (1,2,8),true,(11201/31250)⟩⟩, .regular ⟨.polynomial 47,[43, 20, 514],⟨areaIndex (1,5,9),true,(436769/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[527, 20, 515],⟨areaIndex (2,5,9),true,(12663/40000)⟩⟩, .regular ⟨.polynomial 49,[17, 521, 519],⟨areaIndex (3,4,5),true,(75221/250000)⟩⟩,
   .regular ⟨.polynomial 50,[4, 531, 542, 48, 472],⟨areaIndex (1,2,3),true,(35627/200000)⟩⟩, .regular ⟨.polynomial 51,[49, 2, 532, 531, 26],⟨areaIndex (2,4,9),true,(168699/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(168699/1000000)⟩, ⟨areaIndex (1,2,3),true,(35627/200000)⟩, ⟨areaIndex (3,4,5),true,(75221/250000)⟩,
   ⟨areaIndex (2,5,9),true,(12663/40000)⟩, ⟨areaIndex (1,5,9),true,(436769/1000000)⟩, ⟨areaIndex (1,2,8),true,(11201/31250)⟩,
   ⟨areaIndex (1,2,4),true,(104361/250000)⟩, ⟨areaIndex (0,4,5),true,(343077/1000000)⟩, ⟨areaIndex (0,3,4),true,(199953/500000)⟩,
   ⟨areaIndex (0,3,8),false,(142099/250000)⟩, ⟨areaIndex (3,7,9),true,(12459/100000)⟩, ⟨areaIndex (2,4,7),true,(167481/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 3,[557, 525, 8, 533, 464],⟨areaIndex (0,3,9),true,(52877/250000)⟩⟩, .regular ⟨.polynomial 4,[535, 526, 534, 3, 465],⟨areaIndex (3,5,9),true,(222967/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 524, 550, 4, 517],⟨areaIndex (3,4,8),true,(22979/200000)⟩⟩, .regular ⟨.polynomial 54,[535, 528, 3, 5, 34],⟨areaIndex (2,3,4),true,(168709/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[32, 526, 11, 39, 30],⟨areaIndex (0,5,8),true,(157097/1000000)⟩⟩, .regular ⟨.polynomial 13,[536, 49, 533, 42, 40, 545, 518],⟨areaIndex (5,7,8),true,(101687/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[558, 9, 16, 34, 5, 537, 33],⟨areaIndex (0,7,9),true,(131377/1000000)⟩⟩, .regular ⟨.polynomial 15,[570, 529, 550, 555, 568, 4, 524],⟨areaIndex (1,4,8),true,(106891/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 527, 533, 539, 541, 41, 482],⟨areaIndex (3,5,7),true,(41743/250000)⟩⟩, .regular ⟨.polynomial 59,[572, 528, 561, 13, 22, 7, 523],⟨areaIndex (1,3,7),true,(14847/125000)⟩⟩,
   .regular ⟨.polynomial 20,[562, 25, 1],⟨areaIndex (0,3,5),true,(442933/1000000)⟩⟩, .regular ⟨.polynomial 21,[559, 6, 533],⟨areaIndex (0,4,5),true,(343097/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(343097/1000000)⟩, ⟨areaIndex (0,3,5),true,(442933/1000000)⟩, ⟨areaIndex (1,3,7),true,(14847/125000)⟩,
   ⟨areaIndex (3,5,7),true,(41743/250000)⟩, ⟨areaIndex (1,4,8),true,(106891/1000000)⟩, ⟨areaIndex (0,7,9),true,(131377/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(101687/1000000)⟩, ⟨areaIndex (0,5,8),true,(157097/1000000)⟩, ⟨areaIndex (2,3,4),true,(168709/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(22979/200000)⟩, ⟨areaIndex (3,5,9),true,(222967/1000000)⟩, ⟨areaIndex (0,3,9),true,(52877/250000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 24,[4, 550, 534],⟨areaIndex (1,4,5),true,(44203/100000)⟩⟩, .regular ⟨.polynomial 26,[544, 541, 7],⟨areaIndex (2,5,8),true,(287687/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[11, 538, 536],⟨areaIndex (3,4,5),true,(60179/200000)⟩⟩, .regular ⟨.polynomial 28,[537, 535, 9],⟨areaIndex (4,5,7),true,(287687/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[19],⟨areaIndex (4,5,9),false,(27337/40000)⟩⟩, .support 31 ⟨areaIndex (2,5,9), areaIndex (0,5,9), areaIndex (0,2,9), (1023/1000)⟩ [20, 531] ⟨areaIndex (0,2,9),true,(57519/500000)⟩,
   .support 33 ⟨areaIndex (4,5,7), areaIndex (0,4,5), areaIndex (0,4,7), (1023/1000)⟩ [2, 533] ⟨areaIndex (0,4,7),true,(16021/125000)⟩, .regular ⟨.polynomial 37,[7],⟨areaIndex (0,2,5),true,(343097/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[5],⟨areaIndex (2,3,5),false,(139821/200000)⟩⟩, .regular ⟨.polynomial 39,[17],⟨areaIndex (2,4,5),false,(831291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[539, 13, 37, 574, 4, 555, 25],⟨areaIndex (2,7,9),true,(8161/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[32, 39, 37, 575, 587, 24, 28],⟨areaIndex (1,2,7),true,(78501/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(78501/500000)⟩, ⟨areaIndex (2,7,9),true,(8161/62500)⟩, ⟨areaIndex (2,4,5),false,(831291/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(139821/200000)⟩, ⟨areaIndex (0,2,5),true,(343097/1000000)⟩, ⟨areaIndex (0,4,7),true,(16021/125000)⟩,
   ⟨areaIndex (0,2,9),true,(57519/500000)⟩, ⟨areaIndex (4,5,9),false,(27337/40000)⟩, ⟨areaIndex (4,5,7),true,(287687/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(60179/200000)⟩, ⟨areaIndex (2,5,8),true,(287687/1000000)⟩, ⟨areaIndex (1,4,5),true,(44203/100000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[539, 546, 19, 572, 4, 2],⟨areaIndex (2,5,8),false,(502457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[540, 547, 20, 573, 33, 10],⟨areaIndex (3,4,8),true,(114897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[540, 545, 19, 41, 34, 11, 551],⟨areaIndex (3,4,7),true,(44691/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[539, 0, 567, 17, 588, 16, 15],⟨areaIndex (0,5,7),true,(182997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[6, 12, 559, 39, 592, 590, 589],⟨areaIndex (0,1,7),true,(1579/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[7, 551, 15, 526, 9, 17],⟨areaIndex (0,5,8),true,(491/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 24, 558, 561, 562, 527],⟨areaIndex (2,4,7),true,(41873/250000)⟩⟩, .regular ⟨.polynomial 41,[583, 12, 4],⟨areaIndex (0,3,4),true,(99983/250000)⟩⟩,
   .regular ⟨.polynomial 42,[584, 4, 23],⟨areaIndex (0,3,5),true,(442969/1000000)⟩⟩, .regular ⟨.polynomial 0,[581, 3, 555],⟨areaIndex (0,4,5),true,(4289/12500)⟩⟩,
   .regular ⟨.polynomial 44,[10, 574, 3],⟨areaIndex (1,2,4),true,(208747/500000)⟩⟩, .regular ⟨.polynomial 48,[566, 12, 554],⟨areaIndex (2,5,9),true,(9893/31250)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(9893/31250)⟩, ⟨areaIndex (1,2,4),true,(208747/500000)⟩, ⟨areaIndex (0,4,5),true,(4289/12500)⟩,
   ⟨areaIndex (0,3,5),true,(442969/1000000)⟩, ⟨areaIndex (0,3,4),true,(99983/250000)⟩, ⟨areaIndex (2,4,7),true,(41873/250000)⟩,
   ⟨areaIndex (0,5,8),true,(491/3125)⟩, ⟨areaIndex (0,1,7),true,(1579/15625)⟩, ⟨areaIndex (0,5,7),true,(182997/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(44691/250000)⟩, ⟨areaIndex (3,4,8),true,(114897/1000000)⟩, ⟨areaIndex (2,5,8),false,(502457/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 49,[10, 560, 558],⟨areaIndex (3,4,5),true,(300897/1000000)⟩⟩, .regular ⟨.polynomial 51,[33, 1, 570, 569, 16],⟨areaIndex (2,4,9),true,(168717/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[6, 560, 586, 1, 553],⟨areaIndex (3,4,8),true,(57451/500000)⟩⟩, .regular ⟨.polynomial 54,[571, 564, 1, 2, 22],⟨areaIndex (2,3,4),true,(168721/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[20, 562, 6, 26, 18],⟨areaIndex (0,5,8),true,(19641/125000)⟩⟩, .regular ⟨.polynomial 10,[28, 593, 25, 604, 581, 8, 559],⟨areaIndex (1,5,7),true,(44831/250000)⟩⟩,
   .regular ⟨.polynomial 13,[573, 34, 570, 29, 28, 582, 555],⟨areaIndex (5,7,8),true,(12711/125000)⟩⟩, .regular ⟨.polynomial 16,[3, 562, 568, 574, 576, 27, 517],⟨areaIndex (3,5,7),true,(2609/15625)⟩⟩,
   .regular ⟨.polynomial 20,[596, 16, 0],⟨areaIndex (0,3,5),true,(442973/1000000)⟩⟩, .regular ⟨.polynomial 62,[6, 569, 567],⟨areaIndex (3,4,5),true,(150451/500000)⟩⟩,
   .regular ⟨.polynomial 28,[568, 566, 3],⟨areaIndex (4,5,7),true,(35961/125000)⟩⟩, .regular ⟨.polynomial 38,[1],⟨areaIndex (2,3,5),false,(349549/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(349549/500000)⟩, ⟨areaIndex (4,5,7),true,(35961/125000)⟩, ⟨areaIndex (3,4,5),true,(150451/500000)⟩,
   ⟨areaIndex (0,3,5),true,(442973/1000000)⟩, ⟨areaIndex (3,5,7),true,(2609/15625)⟩, ⟨areaIndex (5,7,8),true,(12711/125000)⟩,
   ⟨areaIndex (1,5,7),true,(44831/250000)⟩, ⟨areaIndex (0,5,8),true,(19641/125000)⟩, ⟨areaIndex (2,3,4),true,(168721/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(57451/500000)⟩, ⟨areaIndex (2,4,9),true,(168717/1000000)⟩, ⟨areaIndex (3,4,5),true,(300897/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[563, 570, 7, 596, 19, 588, 6],⟨areaIndex (1,7,8),true,(108473/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(108473/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(442973/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(208747/500000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(108473/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(349549/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(105461/500000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(150451/500000)⟩, ⟨areaIndex (4,5,7),true,(35961/125000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state46.contains) = true := by decide +kernel
  intro e he
  exact hb47 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhllStage0
