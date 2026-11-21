module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpppppppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppppmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((63897/500000),(335227/500000)), ((14861/125000),(589857/1000000)), ((713113/1000000),(845931/1000000)), ((78443/125000),(907/1000)), ((713113/1000000),(845931/1000000)), ((78443/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((388551/1000000),(19887/31250)), ((280107/1000000),(33963/62500)), ((2743/25000),(113759/250000)), ((58689/125000),(111269/125000)), ((911607/1000000),(1)), ((2427/8000),(582831/1000000))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (1,4,7) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(646680606339/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(611845549/1000000000)⟩, ⟨areaIndex (2,5,9),false,(702511362903/1000000000000)⟩,
   ⟨areaIndex (2,5,7),false,(42420060691/125000000000)⟩, ⟨areaIndex (2,4,9),false,(286887/1000000)⟩, ⟨areaIndex (2,4,5),false,(845931/1000000)⟩,
   ⟨areaIndex (2,3,9),false,(1385377323/8000000000)⟩, ⟨areaIndex (2,3,4),false,(286887/1000000)⟩, ⟨areaIndex (1,4,5),false,(845931/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(607968899601/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(845931/1000000)⟩, ⟨areaIndex (0,2,3),false,(435277797163/500000000000)⟩,
   ⟨areaIndex (0,1,9),false,(82504584597/125000000000)⟩, ⟨areaIndex (0,1,4),false,(190385709399/250000000000)⟩, ⟨areaIndex (0,1,3),false,(404991156961/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(5178635717/40000000000)⟩, ⟨areaIndex (4,7,9),true,(23480729727/200000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(297848896869/1000000000000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(713113/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(154069/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(609376239/1600000000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(86251067253/500000000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(88941941/500000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(15407/125000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(362901540821/1000000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(64722202837/500000000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,4),true,(713113/1000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (646680606339/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (611845549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (702511362903/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (42420060691/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (286887/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (845931/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (1385377323/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (286887/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (845931/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (607968899601/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (845931/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (435277797163/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (82504584597/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (190385709399/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (404991156961/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,8,9) true true
      [((-1),[10, 13]), ((1),[10]), ((1),[4, 13]), ((1),[11, 12]), ((-1),[4, 11]), ((-1),[12])] (5178635717/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,7,9) true true
      [((-1),[8, 13]), ((1),[8]), ((1),[4, 13]), ((1),[9, 12]), ((-1),[4, 9]), ((-1),[12])] (23480729727/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,9) false true
      [((-1),[2, 13]), ((-1),[5, 12]), ((1),[2, 5])] (297848896869/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (713113/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (154069/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (609376239/1600000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (86251067253/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (88941941/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (15407/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (362901540821/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (64722202837/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (713113/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (4,5,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,4,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 2 4 5 8 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 7 2 3 5 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 8 2 4 5 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 9 2 4 7 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 4 2 3 5 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 4 2 5 7 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 5 0 3 4 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 5 0 4 7 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 5 1 3 4 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 2 7 3 5 8 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 2 7 4 5 8 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 2 8 1 4 5 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 7 8 1 2 4 5

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 7 8 2 3 4 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 7 9 0 1 4 5

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,1,4,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,2,7,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (0,3,5,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,3,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (2,4,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (2,5,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (3,5,8,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (4,5,8,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def terms38 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((5573/8000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((5573/8000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation47 : Relation := .fan (0,1,4) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (0,2,9) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (1,5,9) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (2,3,8) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (2,4,8) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (2,5,9) 7

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (3,5,9) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨2,0,1,7,8⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨5,0,2,4,7⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 0 2 1 3 4 9

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 0 4 2 3 5 9

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 0 8 2 3 5 9

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 1 4 0 5 7 9

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 1 4 2 3 5 9

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 1 7 2 4 5 9

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 2 3 4 5 7 9

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 2 4 3 5 8 9

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 2 8 0 1 4 7

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 4 8 2 3 5 9

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 5 9 2 3 7 8

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 7 9 0 2 3 4

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 7 9 0 2 3 8

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 7 9 0 2 4 5

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (2,3,5,7)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (2,7,8,9)

def clause78 : Clause := [(relation78.index facts false).getD []]

def terms79 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause79 : Clause := [(terms79.index facts).getD []]

theorem clause79_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause79).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms79 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms79,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms80 : SignedPoly := [((-1),[(2,4,8),(2,8,9)]), ((-1023/1000),[(2,4,8)]), ((1023/1000),[(4,8,9)])]

def clause80 : Clause := [(terms80.index facts).getD []]

theorem clause80_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause80).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms80 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms80,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation81 : Relation := .fan (0,3,5) 8

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .fan (2,3,5) 7

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .fan (2,3,5) 8

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .plucker ⟨5,0,2,3,7⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .six 0 4 2 3 5 8

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .six 0 9 1 2 4 7

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .six 3 5 0 2 4 8

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .six 7 9 0 2 3 5

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .affine (0,4,5,8)

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .affine (2,3,5,8)

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .affine (2,4,5,7)

def clause97 : Clause := [(relation97.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   clause38_holds S hbox hs,
   clause39_holds S hbox hs,
   clause40_holds S hbox hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   clause79_holds S hs,
   clause80_holds S hs,
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 42, 20],⟨areaIndex (1,4,8),false,(659931/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 33, 21],⟨areaIndex (2,4,8),false,(659931/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[22, 20, 18],⟨areaIndex (4,5,9),true,(63093/200000)⟩⟩, .regular ⟨.polynomial 3,[66, 60, 65, 63, 16],⟨areaIndex (0,2,5),true,(121157/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[67, 49, 66, 55, 17],⟨areaIndex (1,2,5),true,(99803/1000000)⟩⟩, .regular ⟨.polynomial 5,[68, 38, 65, 53, 14],⟨areaIndex (1,2,4),true,(123309/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[66, 43, 65, 45, 17],⟨areaIndex (2,4,9),true,(125557/1000000)⟩⟩, .regular ⟨.polynomial 7,[67, 39, 3, 41, 12],⟨areaIndex (0,2,8),true,(118357/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[68, 38, 0, 43, 6],⟨areaIndex (0,2,7),true,(117173/1000000)⟩⟩, .regular ⟨.polynomial 9,[4, 46, 57, 47, 11],⟨areaIndex (1,2,3),true,(21017/200000)⟩⟩,
   .regular ⟨.polynomial 10,[46, 40, 45, 42, 8],⟨areaIndex (2,5,7),true,(71/625)⟩⟩, .regular ⟨.polynomial 11,[5, 32, 55, 47, 19],⟨areaIndex (2,4,7),true,(119067/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(119067/1000000)⟩, ⟨areaIndex (2,5,7),true,(71/625)⟩, ⟨areaIndex (1,2,3),true,(21017/200000)⟩,
   ⟨areaIndex (0,2,7),true,(117173/1000000)⟩, ⟨areaIndex (0,2,8),true,(118357/1000000)⟩, ⟨areaIndex (2,4,9),true,(125557/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(123309/1000000)⟩, ⟨areaIndex (1,2,5),true,(99803/1000000)⟩, ⟨areaIndex (0,2,5),true,(121157/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(63093/200000)⟩, ⟨areaIndex (2,4,8),false,(659931/1000000)⟩, ⟨areaIndex (1,4,8),false,(659931/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[46, 37, 5, 38, 19],⟨areaIndex (4,8,9),true,(26229/200000)⟩⟩, .regular ⟨.polynomial 13,[59, 29, 54, 36, 14],⟨areaIndex (1,5,8),true,(163377/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[52, 30, 45, 37, 15],⟨areaIndex (2,5,8),true,(3769/25000)⟩⟩, .regular ⟨.polynomial 15,[35, 74, 31, 75, 2, 11, 15],⟨areaIndex (0,2,8),true,(167247/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[54, 68, 38, 7, 53, 70, 18],⟨areaIndex (0,3,7),true,(150719/1000000)⟩⟩, .regular ⟨.polynomial 17,[14, 1, 48, 73, 10, 70, 22],⟨areaIndex (0,8,9),true,(54459/500000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 0, 48, 73, 52, 70, 27],⟨areaIndex (4,7,8),true,(119521/1000000)⟩⟩, .regular ⟨.polynomial 19,[57, 63, 43, 13, 8, 66, 27],⟨areaIndex (2,3,7),true,(70427/500000)⟩⟩,
   .regular ⟨.polynomial 20,[37, 14, 50, 65, 5, 64, 19],⟨areaIndex (2,5,7),true,(136423/1000000)⟩⟩, .regular ⟨.polynomial 21,[79, 6, 47, 17, 77, 59, 26],⟨areaIndex (0,3,8),true,(56343/500000)⟩⟩,
   .regular ⟨.polynomial 22,[41, 18, 74, 58, 77, 1, 24],⟨areaIndex (0,4,7),true,(46281/250000)⟩⟩, .regular ⟨.polynomial 23,[70, 2, 50, 18, 67, 61, 28],⟨areaIndex (1,3,7),true,(28989/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(28989/250000)⟩, ⟨areaIndex (0,4,7),true,(46281/250000)⟩, ⟨areaIndex (0,3,8),true,(56343/500000)⟩,
   ⟨areaIndex (2,5,7),true,(136423/1000000)⟩, ⟨areaIndex (2,3,7),true,(70427/500000)⟩, ⟨areaIndex (4,7,8),true,(119521/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(54459/500000)⟩, ⟨areaIndex (0,3,7),true,(150719/1000000)⟩, ⟨areaIndex (0,2,8),true,(167247/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(3769/25000)⟩, ⟨areaIndex (1,5,8),true,(163377/1000000)⟩, ⟨areaIndex (4,8,9),true,(26229/200000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[47, 53, 40, 4, 46, 54, 27],⟨areaIndex (3,8,9),true,(28109/200000)⟩⟩, .regular ⟨.polynomial 25,[45, 54, 41, 13, 22, 55, 28],⟨areaIndex (4,8,9),true,(144567/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[71, 56, 47, 75, 70, 11, 24],⟨areaIndex (1,5,7),true,(39591/250000)⟩⟩, .regular ⟨.polynomial 27,[21, 44, 72, 57, 22, 8, 32],⟨areaIndex (1,7,8),true,(51977/500000)⟩⟩,
   .regular ⟨.polynomial 28,[67, 43, 53, 58, 65, 9, 32],⟨areaIndex (3,7,8),true,(118837/1000000)⟩⟩, .regular ⟨.polynomial 29,[74, 81, 86, 69, 91, 48, 42],⟨areaIndex (5,7,9),true,(3329/25000)⟩⟩,
   .regular ⟨.polynomial 30,[91, 7, 74],⟨areaIndex (0,1,4),true,(92781/250000)⟩⟩, .regular ⟨.polynomial 31,[22, 83, 60],⟨areaIndex (0,2,9),true,(303173/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 85, 55],⟨areaIndex (0,3,5),true,(149343/500000)⟩⟩, .regular ⟨.polynomial 33,[13, 63, 4],⟨areaIndex (2,3,8),true,(352691/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[22, 64, 15],⟨areaIndex (2,4,8),true,(82897/250000)⟩⟩, .regular ⟨.polynomial 35,[14, 64, 5],⟨areaIndex (2,5,9),true,(362583/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(362583/1000000)⟩, ⟨areaIndex (2,4,8),true,(82897/250000)⟩, ⟨areaIndex (2,3,8),true,(352691/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(149343/500000)⟩, ⟨areaIndex (0,2,9),true,(303173/1000000)⟩, ⟨areaIndex (0,1,4),true,(92781/250000)⟩,
   ⟨areaIndex (5,7,9),true,(3329/25000)⟩, ⟨areaIndex (3,7,8),true,(118837/1000000)⟩, ⟨areaIndex (1,7,8),true,(51977/500000)⟩,
   ⟨areaIndex (1,5,7),true,(39591/250000)⟩, ⟨areaIndex (4,8,9),true,(144567/1000000)⟩, ⟨areaIndex (3,8,9),true,(28109/200000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[59, 11, 52],⟨areaIndex (3,5,9),true,(65309/200000)⟩⟩, .regular ⟨.polynomial 37,[57, 11, 53],⟨areaIndex (4,5,9),true,(330567/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[0],⟨areaIndex (2,5,9),false,(669433/1000000)⟩⟩, .regular ⟨.polynomial 39,[64],⟨areaIndex (4,5,9),false,(4829/8000)⟩⟩,
   .regular ⟨.polynomial 40,[68],⟨areaIndex (3,5,9),false,(4829/8000)⟩⟩, .regular ⟨.polynomial 41,[31],⟨areaIndex (1,2,5),true,(21017/200000)⟩⟩,
   .regular ⟨.polynomial 42,[99],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 43,[71],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[58, 20, 27, 105, 12, 92, 81],⟨areaIndex (2,7,9),true,(7693/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[57, 85, 97, 106, 98, 31, 61],⟨areaIndex (5,7,8),true,(25729/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[55, 1, 98, 37, 13, 84, 9],⟨areaIndex (3,5,7),true,(14581/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[56, 2, 99, 38, 25, 13, 22],⟨areaIndex (3,7,8),true,(9673/62500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(9673/62500)⟩, ⟨areaIndex (3,5,7),true,(14581/40000)⟩, ⟨areaIndex (5,7,8),true,(25729/250000)⟩,
   ⟨areaIndex (2,7,9),true,(7693/62500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (1,2,5),true,(21017/200000)⟩, ⟨areaIndex (3,5,9),false,(4829/8000)⟩, ⟨areaIndex (4,5,9),false,(4829/8000)⟩,
   ⟨areaIndex (2,5,9),false,(669433/1000000)⟩, ⟨areaIndex (4,5,9),true,(330567/1000000)⟩, ⟨areaIndex (3,5,9),true,(65309/200000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[57, 3, 100, 39, 105, 84, 10],⟨areaIndex (4,5,7),true,(355343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[58, 4, 101, 40, 105, 14, 23],⟨areaIndex (4,7,8),true,(69717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[58, 1, 23, 94, 40, 89, 88],⟨areaIndex (2,3,7),true,(178999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[59, 2, 24, 95, 45, 87],⟨areaIndex (2,4,7),true,(26039/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[60, 3, 25, 96, 100, 45, 16],⟨areaIndex (2,7,9),true,(32183/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[9, 76, 38, 19, 9],⟨areaIndex (2,3,8),false,(16581/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[10, 77, 39, 20, 93, 59],⟨areaIndex (2,4,8),false,(23719/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[1, 7, 85, 4, 93, 40],⟨areaIndex (2,5,7),true,(138001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[61, 7, 0, 4, 93, 81, 19],⟨areaIndex (3,7,9),true,(8059/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[62, 77, 42, 22, 120, 26, 119],⟨areaIndex (0,1,8),true,(71283/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,2, false⟩,[63, 78, 43, 23, 118, 15],⟨areaIndex (0,2,8),true,(236451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[64, 79, 44, 24, 96, 84, 22],⟨areaIndex (3,8,9),true,(5767/31250)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(5767/31250)⟩, ⟨areaIndex (0,2,8),true,(236451/1000000)⟩, ⟨areaIndex (0,1,8),true,(71283/500000)⟩,
   ⟨areaIndex (3,7,9),true,(8059/62500)⟩, ⟨areaIndex (2,5,7),true,(138001/1000000)⟩, ⟨areaIndex (2,4,8),false,(23719/40000)⟩,
   ⟨areaIndex (2,3,8),false,(16581/25000)⟩, ⟨areaIndex (2,7,9),true,(32183/250000)⟩, ⟨areaIndex (2,4,7),true,(26039/200000)⟩,
   ⟨areaIndex (2,3,7),true,(178999/1000000)⟩, ⟨areaIndex (4,7,8),true,(69717/500000)⟩, ⟨areaIndex (4,5,7),true,(355343/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[5, 10, 90, 8, 123, 29, 2],⟨areaIndex (0,1,7),true,(73751/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[6, 11, 91, 9, 121, 2],⟨areaIndex (0,2,7),true,(163757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[7, 12, 92, 10, 20, 107, 48],⟨areaIndex (1,5,7),true,(105123/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[8, 13, 93, 11, 99, 48],⟨areaIndex (2,5,7),true,(144943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,4, true⟩,[23, 80, 4, 87, 111, 72, 107],⟨areaIndex (1,4,8),false,(132821/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[24, 81, 5, 88, 21, 102],⟨areaIndex (2,3,8),false,(613191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[25, 82, 6, 89, 105, 71, 59],⟨areaIndex (2,4,8),false,(271093/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[26, 83, 7, 90, 73, 28],⟨areaIndex (2,8,9),false,(122459/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[28, 84, 42, 88, 128, 25, 36],⟨areaIndex (0,2,8),true,(349607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[29, 85, 43, 89, 105, 33],⟨areaIndex (2,5,8),true,(165731/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[42, 24],⟨areaIndex (1,3,5),true,(17843/25000)⟩⟩, .regular ⟨.polynomial 45,[43, 25],⟨areaIndex (1,4,5),true,(17843/25000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(17843/25000)⟩, ⟨areaIndex (1,3,5),true,(17843/25000)⟩, ⟨areaIndex (2,5,8),true,(165731/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(349607/1000000)⟩, ⟨areaIndex (2,8,9),false,(122459/250000)⟩, ⟨areaIndex (2,4,8),false,(271093/500000)⟩,
   ⟨areaIndex (2,3,8),false,(613191/1000000)⟩, ⟨areaIndex (1,4,8),false,(132821/250000)⟩, ⟨areaIndex (2,5,7),true,(144943/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(105123/500000)⟩, ⟨areaIndex (0,2,7),true,(163757/1000000)⟩, ⟨areaIndex (0,1,7),true,(73751/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[102, 26],⟨areaIndex (2,3,5),true,(351383/500000)⟩⟩, .regular ⟨.polynomial 47,[12, 50, 117],⟨areaIndex (0,1,4),true,(212813/500000)⟩⟩,
   .regular ⟨.polynomial 48,[12, 126, 21],⟨areaIndex (0,2,9),true,(385489/1000000)⟩⟩, .regular ⟨.polynomial 48,[84, 127, 22],⟨areaIndex (0,2,7),false,(386237/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[13, 116, 46],⟨areaIndex (1,5,9),true,(218203/500000)⟩⟩, .regular ⟨.polynomial 50,[26, 107, 29],⟨areaIndex (2,3,8),true,(426767/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[26, 108, 28],⟨areaIndex (2,4,8),true,(362629/1000000)⟩⟩, .regular ⟨.polynomial 52,[15, 26, 49],⟨areaIndex (2,5,9),true,(81367/200000)⟩⟩,
   .regular ⟨.polynomial 53,[103, 20, 96],⟨areaIndex (3,5,9),true,(23159/62500)⟩⟩, .regular ⟨.polynomial 54,[144, 117, 38, 75, 91],⟨areaIndex (1,2,5),true,(119067/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[145, 75, 142, 130, 91],⟨areaIndex (1,2,4),true,(128289/1000000)⟩⟩, .regular ⟨.polynomial 55,[146, 113, 14, 133, 7],⟨areaIndex (1,2,8),true,(106573/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(106573/1000000)⟩, ⟨areaIndex (1,2,4),true,(128289/1000000)⟩, ⟨areaIndex (1,2,5),true,(119067/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(23159/62500)⟩, ⟨areaIndex (2,5,9),true,(81367/200000)⟩, ⟨areaIndex (2,4,8),true,(362629/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(426767/1000000)⟩, ⟨areaIndex (1,5,9),true,(218203/500000)⟩, ⟨areaIndex (0,2,7),false,(386237/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(385489/1000000)⟩, ⟨areaIndex (0,1,4),true,(212813/500000)⟩, ⟨areaIndex (2,3,5),true,(351383/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 6,[144, 121, 9, 123, 95],⟨areaIndex (2,4,9),true,(144403/1000000)⟩⟩, .regular ⟨.polynomial 8,[145, 115, 16, 33, 18],⟨areaIndex (0,2,7),true,(206269/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[4, 123, 134, 13, 47],⟨areaIndex (1,2,3),true,(114171/1000000)⟩⟩, .regular ⟨.polynomial 10,[123, 117, 35, 17, 20],⟨areaIndex (2,5,7),true,(32423/200000)⟩⟩,
   .regular ⟨.polynomial 56,[1, 7, 17, 125, 44],⟨areaIndex (1,3,9),true,(4793/40000)⟩⟩, .regular ⟨.polynomial 57,[149, 115, 145, 128, 22],⟨areaIndex (0,3,4),true,(29749/200000)⟩⟩,
   .regular ⟨.polynomial 11,[7, 41, 134, 126, 98],⟨areaIndex (2,4,7),true,(132287/1000000)⟩⟩, .regular ⟨.polynomial 58,[48, 10, 58, 11, 47],⟨areaIndex (0,5,9),true,(247957/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[49, 43, 149, 4, 97],⟨areaIndex (0,5,7),true,(21333/125000)⟩⟩, .regular ⟨.polynomial 13,[22, 109, 16, 116, 52],⟨areaIndex (1,5,8),true,(88599/500000)⟩⟩,
   .regular ⟨.polynomial 60,[130, 13, 14, 122, 50],⟨areaIndex (4,5,9),true,(41631/125000)⟩⟩, .regular ⟨.polynomial 61,[131, 111, 15, 115, 55],⟨areaIndex (2,5,8),true,(172549/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(172549/1000000)⟩, ⟨areaIndex (4,5,9),true,(41631/125000)⟩, ⟨areaIndex (1,5,8),true,(88599/500000)⟩,
   ⟨areaIndex (0,5,7),true,(21333/125000)⟩, ⟨areaIndex (0,5,9),true,(247957/1000000)⟩, ⟨areaIndex (2,4,7),true,(132287/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(29749/200000)⟩, ⟨areaIndex (1,3,9),true,(4793/40000)⟩, ⟨areaIndex (2,5,7),true,(32423/200000)⟩,
   ⟨areaIndex (1,2,3),true,(114171/1000000)⟩, ⟨areaIndex (0,2,7),true,(206269/1000000)⟩, ⟨areaIndex (2,4,9),true,(144403/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 62,[27, 122, 152, 18, 29],⟨areaIndex (0,3,8),true,(133169/1000000)⟩⟩, .regular ⟨.polynomial 63,[144, 22, 122, 160, 8, 157, 108],⟨areaIndex (1,4,9),true,(186857/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[17, 158, 18, 8, 135, 155, 54],⟨areaIndex (0,4,9),true,(19333/50000)⟩⟩, .regular ⟨.polynomial 65,[18, 30, 19, 2, 136, 152, 55],⟨areaIndex (0,8,9),true,(3314/15625)⟩⟩,
   .regular ⟨.polynomial 18,[9, 0, 130, 1, 21, 152, 109],⟨areaIndex (4,7,8),true,(160767/1000000)⟩⟩, .regular ⟨.polynomial 66,[8, 3, 153, 29, 9, 145, 114],⟨areaIndex (5,7,9),true,(31863/200000)⟩⟩,
   .regular ⟨.polynomial 67,[21, 19, 22, 149, 139, 30, 58],⟨areaIndex (1,4,9),true,(102691/500000)⟩⟩, .regular ⟨.polynomial 20,[57, 20, 133, 31, 7, 147, 38],⟨areaIndex (2,5,7),true,(17999/100000)⟩⟩,
   .regular ⟨.polynomial 68,[9, 154, 24, 148, 19, 41, 109],⟨areaIndex (1,7,9),true,(11723/100000)⟩⟩, .regular ⟨.polynomial 69,[56, 142, 3, 144, 10, 54, 61],⟨areaIndex (4,7,9),true,(5169/40000)⟩⟩,
   .regular ⟨.polynomial 70,[129, 21, 122, 145, 25, 27, 111],⟨areaIndex (3,8,9),true,(23957/125000)⟩⟩, .regular ⟨.polynomial 21,[17, 11, 133, 64, 163, 34, 112],⟨areaIndex (0,3,8),true,(138273/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(138273/1000000)⟩, ⟨areaIndex (3,8,9),true,(23957/125000)⟩, ⟨areaIndex (4,7,9),true,(5169/40000)⟩,
   ⟨areaIndex (1,7,9),true,(11723/100000)⟩, ⟨areaIndex (2,5,7),true,(17999/100000)⟩, ⟨areaIndex (1,4,9),true,(102691/500000)⟩,
   ⟨areaIndex (5,7,9),true,(31863/200000)⟩, ⟨areaIndex (4,7,8),true,(160767/1000000)⟩, ⟨areaIndex (0,8,9),true,(3314/15625)⟩,
   ⟨areaIndex (0,4,9),true,(19333/50000)⟩, ⟨areaIndex (1,4,9),true,(186857/1000000)⟩, ⟨areaIndex (0,3,8),true,(133169/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 22,[2, 65, 160, 144, 9, 4, 69],⟨areaIndex (0,4,7),true,(128443/500000)⟩⟩, .regular ⟨.polynomial 71,[35, 139, 153, 40, 0, 25, 42],⟨areaIndex (0,1,7),true,(183467/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[38, 140, 61, 26, 154, 14, 43],⟨areaIndex (1,5,7),true,(110933/500000)⟩⟩, .regular ⟨.polynomial 72,[30, 32, 31, 137, 148, 131, 67],⟨areaIndex (4,8,9),true,(99699/500000)⟩⟩,
   .regular ⟨.polynomial 73,[61, 128, 142, 31, 34, 10, 73],⟨areaIndex (3,7,8),true,(44477/250000)⟩⟩, .regular ⟨.polynomial 27,[30, 67, 41, 143, 31, 12, 118],⟨areaIndex (1,7,8),true,(116701/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[153, 166, 24, 61, 174, 57, 125],⟨areaIndex (4,7,9),true,(72039/500000)⟩⟩, .regular ⟨.polynomial 75,[37, 167, 7, 62, 46, 58, 126],⟨areaIndex (7,8,9),true,(5891/50000)⟩⟩,
   .regular ⟨.polynomial 76,[152, 168, 173, 63, 73, 1, 126],⟨areaIndex (5,7,9),true,(84187/500000)⟩⟩, .regular ⟨.polynomial 31,[31, 169, 64],⟨areaIndex (0,2,9),true,(428001/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 171, 141],⟨areaIndex (0,3,5),true,(324273/1000000)⟩⟩, .regular ⟨.polynomial 77,[68, 15, 72],⟨areaIndex (2,3,5),true,(361757/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(361757/500000)⟩, ⟨areaIndex (0,3,5),true,(324273/1000000)⟩, ⟨areaIndex (0,2,9),true,(428001/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(84187/500000)⟩, ⟨areaIndex (7,8,9),true,(5891/50000)⟩, ⟨areaIndex (4,7,9),true,(72039/500000)⟩,
   ⟨areaIndex (1,7,8),true,(116701/1000000)⟩, ⟨areaIndex (3,7,8),true,(44477/250000)⟩, ⟨areaIndex (4,8,9),true,(99699/500000)⟩,
   ⟨areaIndex (1,5,7),true,(110933/500000)⟩, ⟨areaIndex (0,1,7),true,(183467/1000000)⟩, ⟨areaIndex (0,4,7),true,(128443/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 33,[69, 150, 7],⟨areaIndex (2,3,8),true,(449907/1000000)⟩⟩, .regular ⟨.polynomial 34,[30, 151, 20],⟨areaIndex (2,4,8),true,(193027/500000)⟩⟩,
   .regular ⟨.polynomial 35,[18, 69, 5],⟨areaIndex (2,5,9),true,(59637/125000)⟩⟩, .regular ⟨.polynomial 78,[153, 70, 7],⟨areaIndex (2,8,9),true,(10611/31250)⟩⟩,
   .regular ⟨.polynomial 36,[147, 17, 140],⟨areaIndex (3,5,9),true,(47207/125000)⟩⟩, .regular ⟨.polynomial 37,[145, 13, 141],⟨areaIndex (4,5,9),true,(192699/500000)⟩⟩,
   .regular ⟨.polynomial 38,[0],⟨areaIndex (2,5,9),false,(307301/500000)⟩⟩, .regular ⟨.polynomial 38,[4],⟨areaIndex (4,5,9),false,(65363/125000)⟩⟩,
   .support 79 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [4, 61] ⟨areaIndex (2,4,9),true,(15959/100000)⟩, .support 80 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [7, 61] ⟨areaIndex (4,8,9),true,(100601/500000)⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[143, 174, 21, 20, 12, 178, 1],⟨areaIndex (2,7,9),true,(149953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[140, 0, 183, 45, 12, 11, 6],⟨areaIndex (3,5,7),true,(80691/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(80691/200000)⟩, ⟨areaIndex (2,7,9),true,(149953/1000000)⟩, ⟨areaIndex (4,8,9),true,(100601/500000)⟩,
   ⟨areaIndex (2,4,9),true,(15959/100000)⟩, ⟨areaIndex (4,5,9),false,(65363/125000)⟩, ⟨areaIndex (2,5,9),false,(307301/500000)⟩,
   ⟨areaIndex (4,5,9),true,(192699/500000)⟩, ⟨areaIndex (3,5,9),true,(47207/125000)⟩, ⟨areaIndex (2,8,9),true,(10611/31250)⟩,
   ⟨areaIndex (2,5,9),true,(59637/125000)⟩, ⟨areaIndex (2,4,8),true,(193027/500000)⟩, ⟨areaIndex (2,3,8),true,(449907/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[141, 1, 184, 46, 24, 11, 25],⟨areaIndex (3,7,8),true,(102027/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[142, 2, 185, 47, 190, 169, 7],⟨areaIndex (4,5,7),true,(381503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[143, 3, 186, 48, 190, 12, 4],⟨areaIndex (4,7,8),true,(87269/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[144, 4, 187, 49, 188, 39, 151],⟨areaIndex (5,7,8),true,(6573/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[144, 2, 25, 180, 49, 175, 16],⟨areaIndex (2,3,7),true,(1533/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[145, 3, 26, 181, 54, 173],⟨areaIndex (2,4,7),true,(68127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[146, 4, 27, 182, 186, 9, 15],⟨areaIndex (2,7,9),true,(152691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[95, 7, 35, 2, 95],⟨areaIndex (3,5,7),false,(107077/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[74, 7, 170, 3, 97, 21, 193],⟨areaIndex (0,5,7),true,(47493/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,5,9, false⟩,[75, 8, 171, 4, 14, 16, 157],⟨areaIndex (5,7,9),false,(121491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[147, 8, 38, 4, 179, 167, 17],⟨areaIndex (3,7,9),true,(138849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[148, 163, 47, 21, 180, 168, 18],⟨areaIndex (3,8,9),true,(222907/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(222907/1000000)⟩, ⟨areaIndex (3,7,9),true,(138849/1000000)⟩, ⟨areaIndex (5,7,9),false,(121491/500000)⟩,
   ⟨areaIndex (0,5,7),true,(47493/250000)⟩, ⟨areaIndex (3,5,7),false,(107077/200000)⟩, ⟨areaIndex (2,7,9),true,(152691/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(68127/500000)⟩, ⟨areaIndex (2,3,7),true,(1533/8000)⟩, ⟨areaIndex (5,7,8),true,(6573/62500)⟩,
   ⟨areaIndex (4,7,8),true,(87269/500000)⟩, ⟨areaIndex (4,5,7),true,(381503/1000000)⟩, ⟨areaIndex (3,7,8),true,(102027/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[77, 9, 174, 6, 204, 75],⟨areaIndex (0,2,7),true,(3284/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[78, 10, 175, 7, 63, 73, 51],⟨areaIndex (1,5,7),true,(9427/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,2,5, false⟩,[19, 29, 7, 42, 19],⟨areaIndex (2,5,7),false,(293537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[7, 11, 14, 170, 28, 6],⟨areaIndex (0,5,8),true,(96697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[20, 164, 18, 168, 208, 105, 30],⟨areaIndex (0,2,8),true,(95677/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,4, true⟩,[21, 165, 19, 169, 157, 46],⟨areaIndex (1,4,8),false,(508501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[22, 166, 20, 170, 155, 21],⟨areaIndex (2,4,8),false,(103329/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[23, 167, 21, 171, 187, 28],⟨areaIndex (2,5,8),true,(105841/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[24, 168, 22, 172, 24],⟨areaIndex (4,8,9),false,(42113/125000)⟩⟩, .regular ⟨.polynomial 45,[39, 17],⟨areaIndex (1,4,5),true,(728719/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 206, 15],⟨areaIndex (0,2,9),true,(455867/1000000)⟩⟩, .regular ⟨.polynomial 48,[164, 207, 16],⟨areaIndex (0,2,7),false,(181139/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(181139/500000)⟩, ⟨areaIndex (0,2,9),true,(455867/1000000)⟩, ⟨areaIndex (1,4,5),true,(728719/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(42113/125000)⟩, ⟨areaIndex (2,5,8),true,(105841/500000)⟩, ⟨areaIndex (2,4,8),false,(103329/200000)⟩,
   ⟨areaIndex (1,4,8),false,(508501/1000000)⟩, ⟨areaIndex (0,2,8),true,(95677/250000)⟩, ⟨areaIndex (0,5,8),true,(96697/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(293537/1000000)⟩, ⟨areaIndex (1,5,7),true,(9427/40000)⟩, ⟨areaIndex (0,2,7),true,(3284/15625)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 81,[48, 8, 179],⟨areaIndex (0,3,5),true,(32797/100000)⟩⟩, .regular ⟨.polynomial 49,[11, 52, 40],⟨areaIndex (1,5,9),true,(521279/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[21, 54, 26],⟨areaIndex (2,3,5),true,(77507/100000)⟩⟩, .regular ⟨.polynomial 83,[115, 7, 182],⟨areaIndex (2,3,8),false,(301159/500000)⟩⟩,
   .regular ⟨.polynomial 50,[23, 190, 27],⟨areaIndex (2,3,8),true,(488679/1000000)⟩⟩, .regular ⟨.polynomial 51,[23, 191, 26],⟨areaIndex (2,4,8),true,(25237/62500)⟩⟩,
   .regular ⟨.polynomial 52,[58, 23, 45],⟨areaIndex (2,5,9),true,(100211/200000)⟩⟩, .regular ⟨.polynomial 53,[186, 19, 179],⟨areaIndex (3,5,9),true,(408907/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[184, 34, 180],⟨areaIndex (4,5,9),true,(193601/500000)⟩⟩, .regular ⟨.polynomial 54,[228, 201, 122, 82, 175],⟨areaIndex (1,2,5),true,(120709/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[229, 196, 17, 216, 10],⟨areaIndex (1,2,8),true,(61059/500000)⟩⟩, .regular ⟨.polynomial 8,[227, 197, 18, 29, 16],⟨areaIndex (0,2,7),true,(14331/62500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(14331/62500)⟩, ⟨areaIndex (1,2,8),true,(61059/500000)⟩, ⟨areaIndex (1,2,5),true,(120709/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(193601/500000)⟩, ⟨areaIndex (3,5,9),true,(408907/1000000)⟩, ⟨areaIndex (2,5,9),true,(100211/200000)⟩,
   ⟨areaIndex (2,4,8),true,(25237/62500)⟩, ⟨areaIndex (2,3,8),true,(488679/1000000)⟩, ⟨areaIndex (2,3,8),false,(301159/500000)⟩,
   ⟨areaIndex (2,3,5),true,(77507/100000)⟩, ⟨areaIndex (1,5,9),true,(521279/1000000)⟩, ⟨areaIndex (0,3,5),true,(32797/100000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 9,[2, 205, 216, 9, 41],⟨areaIndex (1,2,3),true,(67773/500000)⟩⟩, .regular ⟨.polynomial 84,[3, 40, 217, 205, 42],⟨areaIndex (1,2,4),true,(557/4000)⟩⟩,
   .regular ⟨.polynomial 85,[11, 200, 33, 18, 10],⟨areaIndex (2,5,7),true,(187019/1000000)⟩⟩, .regular ⟨.polynomial 57,[231, 197, 227, 210, 20],⟨areaIndex (0,3,4),true,(156099/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[10, 197, 43, 198, 19],⟨areaIndex (2,3,4),true,(155517/1000000)⟩⟩, .regular ⟨.polynomial 86,[130, 41, 16, 2, 129],⟨areaIndex (0,5,7),true,(191731/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[131, 10, 17, 11, 130],⟨areaIndex (0,5,9),true,(306963/1000000)⟩⟩, .regular ⟨.polynomial 87,[211, 198, 23, 203, 131],⟨areaIndex (4,5,8),true,(11853/125000)⟩⟩,
   .regular ⟨.polynomial 61,[212, 192, 13, 0, 48],⟨areaIndex (2,5,8),true,(217691/1000000)⟩⟩, .regular ⟨.polynomial 62,[28, 203, 233, 16, 26],⟨areaIndex (0,3,8),true,(19607/125000)⟩⟩,
   .regular ⟨.polynomial 88,[29, 201, 0, 1, 18],⟨areaIndex (0,5,8),true,(57891/500000)⟩⟩, .regular ⟨.polynomial 89,[17, 202, 2, 205, 19],⟨areaIndex (4,5,8),true,(95959/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(95959/1000000)⟩, ⟨areaIndex (0,5,8),true,(57891/500000)⟩, ⟨areaIndex (0,3,8),true,(19607/125000)⟩,
   ⟨areaIndex (2,5,8),true,(217691/1000000)⟩, ⟨areaIndex (4,5,8),true,(11853/125000)⟩, ⟨areaIndex (0,5,9),true,(306963/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(191731/1000000)⟩, ⟨areaIndex (2,3,4),true,(155517/1000000)⟩, ⟨areaIndex (0,3,4),true,(156099/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(187019/1000000)⟩, ⟨areaIndex (1,2,4),true,(557/4000)⟩, ⟨areaIndex (1,2,3),true,(67773/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 90,[228, 16, 22, 217, 53],⟨areaIndex (1,3,9),true,(140753/1000000)⟩⟩, .regular ⟨.polynomial 63,[228, 26, 206, 244, 0, 241, 192],⟨areaIndex (1,4,9),true,(218381/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[23, 238, 205, 242, 5, 10, 22],⟨areaIndex (0,4,5),true,(143099/500000)⟩⟩, .regular ⟨.polynomial 64,[19, 243, 20, 11, 220, 0, 139],⟨areaIndex (0,4,9),true,(17483/40000)⟩⟩,
   .regular ⟨.polynomial 92,[14, 236, 228, 29, 234, 0, 196],⟨areaIndex (2,4,7),true,(145437/1000000)⟩⟩, .regular ⟨.polynomial 66,[11, 3, 237, 31, 10, 229, 198],⟨areaIndex (5,7,9),true,(181459/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[12, 4, 238, 32, 11, 230, 44],⟨areaIndex (0,1,4),true,(7109/12500)⟩⟩, .regular ⟨.polynomial 20,[51, 17, 217, 33, 10, 231, 37],⟨areaIndex (2,5,7),true,(201889/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[54, 225, 2, 15, 23, 51, 144],⟨areaIndex (4,7,9),true,(38009/250000)⟩⟩, .regular ⟨.polynomial 22,[0, 146, 241, 225, 5, 1, 62],⟨areaIndex (0,4,7),true,(320497/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[213, 51, 206, 53, 26, 220, 43],⟨areaIndex (3,8,9),true,(2983/12500)⟩⟩, .regular ⟨.polynomial 71,[4, 221, 235, 42, 1, 24, 40],⟨areaIndex (0,1,7),true,(247019/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(247019/1000000)⟩, ⟨areaIndex (3,8,9),true,(2983/12500)⟩, ⟨areaIndex (0,4,7),true,(320497/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(38009/250000)⟩, ⟨areaIndex (2,5,7),true,(201889/1000000)⟩, ⟨areaIndex (0,1,4),true,(7109/12500)⟩,
   ⟨areaIndex (5,7,9),true,(181459/1000000)⟩, ⟨areaIndex (2,4,7),true,(145437/1000000)⟩, ⟨areaIndex (0,4,9),true,(17483/40000)⟩,
   ⟨areaIndex (0,4,5),true,(143099/500000)⟩, ⟨areaIndex (1,4,9),true,(218381/1000000)⟩, ⟨areaIndex (1,3,9),true,(140753/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 26,[38, 222, 58, 25, 236, 15, 41],⟨areaIndex (1,5,7),true,(52107/200000)⟩⟩, .regular ⟨.polynomial 93,[253, 216, 249, 34, 44, 221, 42],⟨areaIndex (0,3,5),true,(168387/500000)⟩⟩,
   .regular ⟨.polynomial 72,[30, 32, 31, 220, 231, 14, 150],⟨areaIndex (4,8,9),true,(121629/500000)⟩⟩, .regular ⟨.polynomial 73,[58, 211, 225, 31, 34, 9, 68],⟨areaIndex (3,7,8),true,(235151/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[37, 248, 2, 57, 153, 53, 207],⟨areaIndex (5,7,9),true,(93183/500000)⟩⟩, .regular ⟨.polynomial 75,[36, 249, 19, 58, 48, 54, 208],⟨areaIndex (7,8,9),true,(35189/250000)⟩⟩,
   .regular ⟨.polynomial 31,[30, 250, 59],⟨areaIndex (0,2,9),true,(474987/1000000)⟩⟩, .regular ⟨.polynomial 95,[255, 20, 19],⟨areaIndex (0,4,5),true,(304741/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[39, 23, 223],⟨areaIndex (2,3,5),true,(79937/100000)⟩⟩, .regular ⟨.polynomial 96,[157, 24, 224],⟨areaIndex (2,3,8),false,(596309/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[65, 232, 6],⟨areaIndex (2,3,8),true,(16243/31250)⟩⟩, .regular ⟨.polynomial 97,[18, 15, 69],⟨areaIndex (2,4,5),true,(728829/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(728829/1000000)⟩, ⟨areaIndex (2,3,8),true,(16243/31250)⟩, ⟨areaIndex (2,3,8),false,(596309/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(79937/100000)⟩, ⟨areaIndex (0,4,5),true,(304741/1000000)⟩, ⟨areaIndex (0,2,9),true,(474987/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(35189/250000)⟩, ⟨areaIndex (5,7,9),true,(93183/500000)⟩, ⟨areaIndex (3,7,8),true,(235151/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(121629/500000)⟩, ⟨areaIndex (0,3,5),true,(168387/500000)⟩, ⟨areaIndex (1,5,7),true,(52107/200000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 78,[234, 65, 6],⟨areaIndex (2,8,9),true,(386447/1000000)⟩⟩, .regular ⟨.polynomial 36,[228, 14, 221],⟨areaIndex (3,5,9),true,(1327/3125)⟩⟩,
   .regular ⟨.polynomial 37,[26, 11, 222],⟨areaIndex (4,5,9),true,(432217/1000000)⟩⟩, .regular ⟨.polynomial 38,[0],⟨areaIndex (2,5,9),false,(567783/1000000)⟩⟩,
   .support 79 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [3, 57] ⟨areaIndex (2,4,9),true,(191279/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[222, 253, 19, 17, 10, 257, 0],⟨areaIndex (2,7,9),true,(85763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[219, 0, 262, 42, 32, 7, 19],⟨areaIndex (3,7,8),true,(15201/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[220, 1, 263, 43, 11, 7, 4],⟨areaIndex (4,5,7),true,(41769/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[220, 0, 19, 256, 43, 39, 11],⟨areaIndex (2,3,7),true,(53669/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,5,9, false⟩,[11, 2, 243, 0, 5, 7, 229],⟨areaIndex (5,7,9),false,(175119/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(175119/1000000)⟩, ⟨areaIndex (2,3,7),true,(53669/250000)⟩, ⟨areaIndex (4,5,7),true,(41769/100000)⟩,
   ⟨areaIndex (3,7,8),true,(15201/62500)⟩, ⟨areaIndex (2,7,9),true,(85763/500000)⟩, ⟨areaIndex (2,4,9),true,(191279/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(567783/1000000)⟩, ⟨areaIndex (4,5,9),true,(432217/1000000)⟩, ⟨areaIndex (3,5,9),true,(1327/3125)⟩,
   ⟨areaIndex (2,8,9),true,(386447/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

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
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  exact false_of_endpoints (l := 17) (u := 0)
    (index := areaIndex (5,7,9)) (low := (93183/500000))
    (high := (175119/1000000)) hb18
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppppmStage0
