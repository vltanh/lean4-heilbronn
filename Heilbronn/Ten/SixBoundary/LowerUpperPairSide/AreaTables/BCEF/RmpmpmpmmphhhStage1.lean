module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpmpmpmmpHHH-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphhhStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((358691/1000000),(589357/1000000)), ((29003/200000),(201211/500000)), ((294751/500000),(27527/31250)), ((633933/1000000),(907/1000)), ((78551/200000),(611451/1000000)), ((384667/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((492529/1000000),(717849/1000000)), ((130121/500000),(500141/1000000)), ((150123/250000),(82561/100000)), ((616971/1000000),(163007/200000)), ((749237/1000000),(1)), ((7899/62500),(103731/250000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(803936959/1000000000)⟩, ⟨areaIndex (3,4,9),false,(1554206631/3125000000)⟩, ⟨areaIndex (3,4,7),false,(43993536471/100000000000)⟩,
   ⟨areaIndex (2,4,5),false,(336797709529/500000000000)⟩, ⟨areaIndex (2,3,8),false,(549058459/1562500000)⟩, ⟨areaIndex (2,3,5),false,(472588157/500000000)⟩,
   ⟨areaIndex (2,3,4),false,(588947529/1000000000)⟩, ⟨areaIndex (1,5,9),false,(45757760193/50000000000)⟩, ⟨areaIndex (1,3,9),false,(16685374269/25000000000)⟩,
   ⟨areaIndex (1,3,5),false,(197302721/200000000)⟩, ⟨areaIndex (1,3,4),false,(34896721929/50000000000)⟩, ⟨areaIndex (1,2,4),false,(735849/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(667415043/1000000000)⟩, ⟨areaIndex (0,5,9),false,(641309/1000000)⟩, ⟨areaIndex (0,3,9),false,(97577/125000)⟩,
   ⟨areaIndex (0,3,5),false,(641309/1000000)⟩, ⟨areaIndex (0,3,4),false,(53320632829/100000000000)⟩, ⟨areaIndex (0,2,4),false,(784227981617/1000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(27161165111/31250000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(11489576219/50000000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(78551/200000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(289925791329/1000000000000)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(200332344571/500000000000)⟩,
   ⟨areaIndex (1,5,7),true,(87024742431/500000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(357422829389/500000000000)⟩, ⟨areaIndex (1,3,4),true,(407988697/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(26517232221/250000000000)⟩, ⟨areaIndex (0,4,7),true,(229373536511/1000000000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(473547778321/1000000000000)⟩, ⟨areaIndex (0,2,3),true,(130236677371/250000000000)⟩,
   ⟨areaIndex (0,1,9),true,(175259121213/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(63211387543/250000000000)⟩, ⟨areaIndex (0,1,7),true,(137047676061/1000000000000)⟩,
   ⟨areaIndex (0,1,4),true,(11693855417/50000000000)⟩, ⟨areaIndex (0,1,3),true,(39860521863/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (803936959/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (1554206631/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,7) true false
      [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((1),[]), ((1),[3, 8])] (43993536471/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (336797709529/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (549058459/1562500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (472588157/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (588947529/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (45757760193/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (16685374269/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (197302721/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (34896721929/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (735849/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (667415043/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (641309/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (97577/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (641309/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (53320632829/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (784227981617/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (27161165111/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (11489576219/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (78551/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (289925791329/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (200332344571/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (87024742431/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (357422829389/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (407988697/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,8) false true
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (26517232221/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (229373536511/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (473547778321/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (130236677371/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (175259121213/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (63211387543/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (137047676061/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (11693855417/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (39860521863/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (1,5,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,1,4,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,3,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 2 1 3 4 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 8 1 3 4 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 9 1 3 4 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 9 1 3 5 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 3 0 2 7 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 3 0 5 7 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 3 2 4 5 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 3 2 5 7 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 3 4 5 8 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 4 0 3 5 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 3 9 2 4 5 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 4 7 2 3 5 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 4 8 1 3 5 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 4 8 2 3 5 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,3,4,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,3,5,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,3,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,4,7,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,5,7,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,7,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (1,2,3,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (1,3,4,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,3,4,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,4,5,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (3,4,8,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (3,5,7,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (3,5,8,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def terms39 : SignedPoly := [((54601/62500),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((1),[(2,5,9),(0,5,9)]), ((1023/1000),[(2,5,9)]), ((1023/1000),[(0,2,9)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 5) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms41 : SignedPoly := [((1),[(3,4,7),(3,4,9)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(4,7,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms42 : SignedPoly := [((1),[(3,4,9),(3,4,7)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,7,9)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 7) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms43 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation47 : Relation := .fan (0,2,4) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (0,3,5) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (0,3,9) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (0,8,9) 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (1,2,3) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (1,3,9) 7

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (3,4,7) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (3,4,9) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (3,5,9) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨3,0,4,8,9⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 7 9 0 1 2 3

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 8 9 2 3 4 5

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (0,2,4,7)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 2 5 1 3 4 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 4 8 1 2 3 5

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (1,4,7,9)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (1,8,9) 7

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 3 5 1 4 8 9

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .fan (1,2,8) 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (1,2,4,7)

def clause66 : Clause := [(relation66.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   clause39_holds S hbox hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[58, 55, 28],⟨areaIndex (0,3,4),true,(73017/250000)⟩⟩, .regular ⟨.polynomial 1,[57, 54, 23],⟨areaIndex (0,4,9),true,(415373/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[15, 55, 22],⟨areaIndex (0,5,7),false,(455309/1000000)⟩⟩, .regular ⟨.polynomial 3,[48, 46, 23],⟨areaIndex (1,5,9),true,(360049/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[45, 39, 44, 41, 7],⟨areaIndex (2,3,7),true,(27169/200000)⟩⟩, .regular ⟨.polynomial 5,[72, 34, 4, 52, 15],⟨areaIndex (0,3,7),true,(198261/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[73, 32, 64, 54, 21],⟨areaIndex (1,3,8),true,(40367/250000)⟩⟩, .regular ⟨.polynomial 7,[69, 33, 65, 47, 11],⟨areaIndex (0,3,5),true,(40193/125000)⟩⟩,
   .regular ⟨.polynomial 7,[70, 34, 66, 48, 23],⟨areaIndex (2,3,8),true,(88093/500000)⟩⟩, .regular ⟨.polynomial 8,[57, 38, 56, 39, 19],⟨areaIndex (3,5,7),true,(37269/125000)⟩⟩,
   .regular ⟨.polynomial 9,[3, 37, 56, 38, 20],⟨areaIndex (3,8,9),true,(101723/1000000)⟩⟩, .regular ⟨.polynomial 10,[51, 38, 50, 41, 17],⟨areaIndex (3,5,9),true,(343451/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(343451/1000000)⟩, ⟨areaIndex (3,8,9),true,(101723/1000000)⟩, ⟨areaIndex (3,5,7),true,(37269/125000)⟩,
   ⟨areaIndex (2,3,8),true,(88093/500000)⟩, ⟨areaIndex (0,3,5),true,(40193/125000)⟩, ⟨areaIndex (1,3,8),true,(40367/250000)⟩,
   ⟨areaIndex (0,3,7),true,(198261/1000000)⟩, ⟨areaIndex (2,3,7),true,(27169/200000)⟩, ⟨areaIndex (1,5,9),true,(360049/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(455309/1000000)⟩, ⟨areaIndex (0,4,9),true,(415373/1000000)⟩, ⟨areaIndex (0,3,4),true,(73017/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[11, 33, 10, 40, 13],⟨areaIndex (0,4,8),true,(66143/500000)⟩⟩, .regular ⟨.polynomial 12,[62, 73, 42, 81, 60, 74, 31],⟨areaIndex (1,4,7),true,(124177/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[43, 78, 0, 72, 61, 1, 24],⟨areaIndex (0,7,8),true,(135249/1000000)⟩⟩, .regular ⟨.polynomial 14,[64, 68, 44, 78, 62, 13, 29],⟨areaIndex (1,4,7),true,(160731/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[64, 69, 6, 79, 63, 70, 30],⟨areaIndex (1,5,7),true,(92671/500000)⟩⟩, .regular ⟨.polynomial 16,[48, 84, 70, 69, 76, 64, 25],⟨areaIndex (0,2,7),true,(53689/500000)⟩⟩,
   .regular ⟨.polynomial 17,[38, 85, 71, 66, 72, 65, 26],⟨areaIndex (0,5,7),true,(194029/1000000)⟩⟩, .regular ⟨.polynomial 17,[39, 86, 72, 67, 73, 66, 16],⟨areaIndex (1,3,9),true,(284417/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[58, 67, 55, 69, 57, 68, 32],⟨areaIndex (4,5,7),true,(211187/1000000)⟩⟩, .regular ⟨.polynomial 19,[56, 14, 53, 69, 55, 68, 33],⟨areaIndex (5,7,8),true,(32197/200000)⟩⟩,
   .regular ⟨.polynomial 20,[46, 61, 43, 62, 45, 13, 28],⟨areaIndex (5,8,9),true,(193017/1000000)⟩⟩, .regular ⟨.polynomial 21,[15, 59, 49, 84, 81, 61, 29],⟨areaIndex (0,5,8),true,(187571/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(187571/1000000)⟩, ⟨areaIndex (5,8,9),true,(193017/1000000)⟩, ⟨areaIndex (5,7,8),true,(32197/200000)⟩,
   ⟨areaIndex (4,5,7),true,(211187/1000000)⟩, ⟨areaIndex (1,3,9),true,(284417/1000000)⟩, ⟨areaIndex (0,5,7),true,(194029/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(53689/500000)⟩, ⟨areaIndex (1,5,7),true,(92671/500000)⟩, ⟨areaIndex (1,4,7),true,(160731/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(135249/1000000)⟩, ⟨areaIndex (1,4,7),true,(124177/1000000)⟩, ⟨areaIndex (0,4,8),true,(66143/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[3, 63, 59, 51, 61, 12, 27],⟨areaIndex (3,7,9),true,(14387/125000)⟩⟩, .regular ⟨.polynomial 23,[13, 62, 58, 54, 64, 4, 30],⟨areaIndex (4,7,9),true,(136929/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[74, 47, 22, 54, 6, 50, 26],⟨areaIndex (1,4,8),true,(78623/500000)⟩⟩, .regular ⟨.polynomial 25,[67, 48, 60, 55, 66, 51, 27],⟨areaIndex (2,4,8),true,(24663/200000)⟩⟩,
   .regular ⟨.polynomial 26,[86, 15, 56],⟨areaIndex (0,3,4),true,(159143/500000)⟩⟩, .regular ⟨.polynomial 27,[87, 5, 55],⟨areaIndex (0,3,5),true,(373571/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[24, 83, 5],⟨areaIndex (0,3,9),true,(406357/1000000)⟩⟩, .regular ⟨.polynomial 29,[87, 84, 5],⟨areaIndex (0,4,9),true,(229651/500000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 85, 52],⟨areaIndex (0,5,9),true,(380029/1000000)⟩⟩, .regular ⟨.polynomial 31,[18, 86, 52],⟨areaIndex (0,8,9),true,(321249/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[85, 81, 29],⟨areaIndex (1,2,3),true,(64369/200000)⟩⟩, .regular ⟨.polynomial 33,[28, 8, 63],⟨areaIndex (1,3,4),true,(205857/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(205857/500000)⟩, ⟨areaIndex (1,2,3),true,(64369/200000)⟩, ⟨areaIndex (0,8,9),true,(321249/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(380029/1000000)⟩, ⟨areaIndex (0,4,9),true,(229651/500000)⟩, ⟨areaIndex (0,3,9),true,(406357/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(373571/1000000)⟩, ⟨areaIndex (0,3,4),true,(159143/500000)⟩, ⟨areaIndex (2,4,8),true,(24663/200000)⟩,
   ⟨areaIndex (1,4,8),true,(78623/500000)⟩, ⟨areaIndex (4,7,9),true,(136929/1000000)⟩, ⟨areaIndex (3,7,9),true,(14387/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[27, 8, 64],⟨areaIndex (2,3,4),true,(392501/1000000)⟩⟩, .regular ⟨.polynomial 35,[74, 72, 16],⟨areaIndex (2,4,5),true,(397187/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[66, 27, 59],⟨areaIndex (3,4,9),true,(287723/1000000)⟩⟩, .regular ⟨.polynomial 37,[65, 64, 17],⟨areaIndex (3,5,7),true,(69397/200000)⟩⟩,
   .regular ⟨.polynomial 38,[66, 29, 17],⟨areaIndex (3,5,9),true,(19387/50000)⟩⟩, .regular ⟨.polynomial 39,[71],⟨areaIndex (3,5,9),false,(97577/125000)⟩⟩,
   .support 40 ⟨areaIndex (2,5,9), areaIndex (0,5,9), areaIndex (0,2,9), (1023/1000)⟩ [75, 55] ⟨areaIndex (0,2,9),true,(104097/1000000)⟩, .support 41 ⟨areaIndex (3,4,7), areaIndex (3,4,9), areaIndex (4,7,9), (1023/1000)⟩ [72, 44] ⟨areaIndex (4,7,9),true,(448/3125)⟩,
   .support 42 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [5, 46] ⟨areaIndex (3,7,9),true,(163989/1000000)⟩, .regular ⟨.polynomial 43,[10],⟨areaIndex (1,2,5),true,(64369/200000)⟩⟩,
   .regular ⟨.polynomial 44,[76],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 45,[10],⟨areaIndex (2,4,5),false,(607499/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(607499/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(64369/200000)⟩,
   ⟨areaIndex (3,7,9),true,(163989/1000000)⟩, ⟨areaIndex (4,7,9),true,(448/3125)⟩, ⟨areaIndex (0,2,9),true,(104097/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(97577/125000)⟩, ⟨areaIndex (3,5,9),true,(19387/50000)⟩, ⟨areaIndex (3,5,7),true,(69397/200000)⟩,
   ⟨areaIndex (3,4,9),true,(287723/1000000)⟩, ⟨areaIndex (2,4,5),true,(397187/1000000)⟩, ⟨areaIndex (2,3,4),true,(392501/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[64, 76, 35, 106, 17, 9],⟨areaIndex (3,8,9),true,(121059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[64, 75, 25, 107, 6, 88, 82],⟨areaIndex (2,8,9),true,(60791/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[63, 70, 103, 31, 118, 4, 100],⟨areaIndex (1,2,7),true,(63093/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[63, 46, 98, 0, 117, 112, 22],⟨areaIndex (0,4,7),true,(8851/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[63, 89, 36, 1, 94, 2, 73],⟨areaIndex (7,8,9),true,(491/4000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[62, 79, 97, 46, 103, 92, 86],⟨areaIndex (2,8,9),true,(123443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[62, 9, 97, 101, 118, 112, 20],⟨areaIndex (0,7,8),true,(2051/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[62, 75, 98, 38, 28, 79, 76],⟨areaIndex (4,7,8),true,(12441/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[9, 16, 91, 51, 10, 104],⟨areaIndex (1,5,7),true,(196423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 36, 92, 94, 20, 97],⟨areaIndex (2,3,7),true,(20791/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 37, 93, 95, 97, 19, 17],⟨areaIndex (3,7,9),true,(16793/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[60, 80, 10, 87, 30, 27],⟨areaIndex (0,4,8),true,(145403/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(145403/1000000)⟩, ⟨areaIndex (3,7,9),true,(16793/100000)⟩, ⟨areaIndex (2,3,7),true,(20791/125000)⟩,
   ⟨areaIndex (1,5,7),true,(196423/1000000)⟩, ⟨areaIndex (4,7,8),true,(12441/125000)⟩, ⟨areaIndex (0,7,8),true,(2051/12500)⟩,
   ⟨areaIndex (2,8,9),true,(123443/1000000)⟩, ⟨areaIndex (7,8,9),true,(491/4000)⟩, ⟨areaIndex (0,4,7),true,(8851/31250)⟩,
   ⟨areaIndex (1,2,7),true,(63093/500000)⟩, ⟨areaIndex (2,8,9),true,(60791/500000)⟩, ⟨areaIndex (3,8,9),true,(121059/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[61, 81, 11, 88, 30, 117, 27],⟨areaIndex (0,5,8),true,(6223/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[62, 82, 12, 89, 3, 98, 92],⟨areaIndex (2,7,8),true,(106711/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[0, 87],⟨areaIndex (2,3,5),true,(706561/1000000)⟩⟩, .regular ⟨.polynomial 47,[45, 11, 100],⟨areaIndex (0,2,4),true,(48361/100000)⟩⟩,
   .regular ⟨.polynomial 0,[122, 4, 92],⟨areaIndex (0,3,4),true,(331403/1000000)⟩⟩, .regular ⟨.polynomial 48,[123, 4, 91],⟨areaIndex (0,3,5),true,(24071/62500)⟩⟩,
   .regular ⟨.polynomial 49,[60, 119, 7],⟨areaIndex (0,3,9),true,(459191/1000000)⟩⟩, .regular ⟨.polynomial 1,[15, 120, 23],⟨areaIndex (0,4,9),true,(64949/125000)⟩⟩,
   .regular ⟨.polynomial 50,[13, 121, 15],⟨areaIndex (0,8,9),true,(37983/100000)⟩⟩, .regular ⟨.polynomial 51,[18, 116, 11],⟨areaIndex (1,2,3),true,(192757/500000)⟩⟩,
   .regular ⟨.polynomial 52,[117, 113, 11],⟨areaIndex (1,3,9),true,(35393/100000)⟩⟩, .regular ⟨.polynomial 3,[14, 114, 91],⟨areaIndex (1,5,9),true,(382423/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(382423/1000000)⟩, ⟨areaIndex (1,3,9),true,(35393/100000)⟩, ⟨areaIndex (1,2,3),true,(192757/500000)⟩,
   ⟨areaIndex (0,8,9),true,(37983/100000)⟩, ⟨areaIndex (0,4,9),true,(64949/125000)⟩, ⟨areaIndex (0,3,9),true,(459191/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(24071/62500)⟩, ⟨areaIndex (0,3,4),true,(331403/1000000)⟩, ⟨areaIndex (0,2,4),true,(48361/100000)⟩,
   ⟨areaIndex (2,3,5),true,(706561/1000000)⟩, ⟨areaIndex (2,7,8),true,(106711/1000000)⟩, ⟨areaIndex (0,5,8),true,(6223/31250)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 53,[100, 97, 16],⟨areaIndex (3,4,7),true,(35691/125000)⟩⟩, .regular ⟨.polynomial 54,[101, 24, 94],⟨areaIndex (3,4,9),true,(307059/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[100, 25, 51],⟨areaIndex (3,5,9),true,(101769/250000)⟩⟩, .regular ⟨.polynomial 4,[38, 110, 12, 112, 27],⟨areaIndex (2,3,7),true,(168251/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[143, 3, 11, 123, 86],⟨areaIndex (0,3,7),true,(20723/100000)⟩⟩, .regular ⟨.polynomial 7,[139, 103, 135, 14, 92],⟨areaIndex (2,3,8),true,(22251/125000)⟩⟩,
   .regular ⟨.polynomial 56,[136, 4, 11, 106, 94],⟨areaIndex (3,8,9),true,(66823/500000)⟩⟩, .regular ⟨.polynomial 11,[14, 100, 11, 107, 80],⟨areaIndex (0,4,8),true,(159129/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[111, 147, 133, 10, 37, 127, 88],⟨areaIndex (0,2,7),true,(123767/1000000)⟩⟩, .regular ⟨.polynomial 17,[101, 148, 134, 129, 48, 128, 89],⟨areaIndex (0,5,7),true,(104053/500000)⟩⟩,
   .regular ⟨.polynomial 18,[44, 129, 117, 46, 119, 130, 94],⟨areaIndex (4,5,7),true,(53081/250000)⟩⟩, .regular ⟨.polynomial 21,[17, 55, 109, 19, 141, 45, 89],⟨areaIndex (0,5,8),true,(109863/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(109863/500000)⟩, ⟨areaIndex (4,5,7),true,(53081/250000)⟩, ⟨areaIndex (0,5,7),true,(104053/500000)⟩,
   ⟨areaIndex (0,2,7),true,(123767/1000000)⟩, ⟨areaIndex (0,4,8),true,(159129/1000000)⟩, ⟨areaIndex (3,8,9),true,(66823/500000)⟩,
   ⟨areaIndex (2,3,8),true,(22251/125000)⟩, ⟨areaIndex (0,3,7),true,(20723/100000)⟩, ⟨areaIndex (2,3,7),true,(168251/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(101769/250000)⟩, ⟨areaIndex (3,4,9),true,(307059/1000000)⟩, ⟨areaIndex (3,4,7),true,(35691/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 23,[9, 121, 117, 11, 123, 1, 37],⟨areaIndex (4,7,9),true,(151341/1000000)⟩⟩, .regular ⟨.polynomial 24,[133, 106, 13, 113, 14, 109, 43],⟨areaIndex (1,4,8),true,(17289/100000)⟩⟩,
   .regular ⟨.polynomial 25,[23, 107, 119, 114, 125, 110, 44],⟨areaIndex (2,4,8),true,(8031/62500)⟩⟩, .regular ⟨.polynomial 57,[155, 28, 17, 140, 154, 118, 105],⟨areaIndex (1,7,9),true,(101869/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[118, 34, 50, 9, 25, 109, 94],⟨areaIndex (5,8,9),true,(44239/200000)⟩⟩, .regular ⟨.polynomial 59,[8, 37, 126],⟨areaIndex (0,2,4),true,(499999/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[148, 10, 118],⟨areaIndex (0,3,4),true,(345129/1000000)⟩⟩, .regular ⟨.polynomial 27,[149, 7, 117],⟨areaIndex (0,3,5),true,(202863/500000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 145, 33],⟨areaIndex (0,3,9),true,(1463/3125)⟩⟩, .regular ⟨.polynomial 29,[41, 146, 8],⟨areaIndex (0,4,9),true,(527573/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 147, 114],⟨areaIndex (0,5,9),true,(197053/500000)⟩⟩, .regular ⟨.polynomial 32,[44, 142, 19],⟨areaIndex (1,2,3),true,(387437/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(387437/1000000)⟩, ⟨areaIndex (0,5,9),true,(197053/500000)⟩, ⟨areaIndex (0,4,9),true,(527573/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(1463/3125)⟩, ⟨areaIndex (0,3,5),true,(202863/500000)⟩, ⟨areaIndex (0,3,4),true,(345129/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(499999/1000000)⟩, ⟨areaIndex (5,8,9),true,(44239/200000)⟩, ⟨areaIndex (1,7,9),true,(101869/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(8031/62500)⟩, ⟨areaIndex (1,4,8),true,(17289/100000)⟩, ⟨areaIndex (4,7,9),true,(151341/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 33,[89, 10, 124],⟨areaIndex (1,3,4),true,(213679/500000)⟩⟩, .regular ⟨.polynomial 34,[19, 10, 125],⟨areaIndex (2,3,4),true,(24969/62500)⟩⟩,
   .regular ⟨.polynomial 35,[135, 133, 15],⟨areaIndex (2,4,5),true,(99581/250000)⟩⟩, .regular ⟨.polynomial 36,[127, 20, 120],⟨areaIndex (3,4,9),true,(159823/500000)⟩⟩,
   .regular ⟨.polynomial 38,[126, 21, 11],⟨areaIndex (3,5,9),true,(447841/1000000)⟩⟩, .support 42 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [1, 103] ⟨areaIndex (3,7,9),true,(22773/125000)⟩,
   .regular ⟨.polynomial 43,[6],⟨areaIndex (1,2,5),true,(387437/1000000)⟩⟩, .regular ⟨.polynomial 45,[5],⟨areaIndex (2,4,5),false,(37531/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[121, 141, 52, 23, 35, 50, 125],⟨areaIndex (7,8,9),true,(138009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[121, 133, 25, 163, 12, 5],⟨areaIndex (3,8,9),true,(68703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[119, 126, 159, 24, 174, 3, 156],⟨areaIndex (1,2,7),true,(67849/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[120, 127, 160, 25, 27, 131, 128],⟨areaIndex (4,7,8),true,(102589/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(102589/1000000)⟩, ⟨areaIndex (1,2,7),true,(67849/500000)⟩, ⟨areaIndex (3,8,9),true,(68703/500000)⟩,
   ⟨areaIndex (7,8,9),true,(138009/1000000)⟩, ⟨areaIndex (2,4,5),false,(37531/62500)⟩, ⟨areaIndex (1,2,5),true,(387437/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(22773/125000)⟩, ⟨areaIndex (3,5,9),true,(447841/1000000)⟩, ⟨areaIndex (3,4,9),true,(159823/500000)⟩,
   ⟨areaIndex (2,4,5),true,(99581/250000)⟩, ⟨areaIndex (2,3,4),true,(24969/62500)⟩, ⟨areaIndex (1,3,4),true,(213679/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[120, 32, 155, 1, 174, 18, 17],⟨areaIndex (0,4,7),true,(293579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[117, 7, 21, 156, 173, 167, 40],⟨areaIndex (0,7,8),true,(883/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[6, 27, 145, 147, 12, 47],⟨areaIndex (2,3,7),true,(85649/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 28, 146, 148, 150, 11, 10],⟨areaIndex (3,7,9),true,(11441/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[113, 133, 6, 140, 21, 18],⟨areaIndex (0,4,8),true,(40797/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[114, 134, 7, 141, 2, 150, 144],⟨areaIndex (2,7,8),true,(107641/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[0, 139],⟨areaIndex (2,3,5),true,(707491/1000000)⟩⟩, .regular ⟨.polynomial 47,[34, 6, 152],⟨areaIndex (0,2,4),true,(255173/500000)⟩⟩,
   .regular ⟨.polynomial 0,[174, 3, 144],⟨areaIndex (0,3,4),true,(87297/250000)⟩⟩, .regular ⟨.polynomial 49,[40, 170, 5],⟨areaIndex (0,3,9),true,(241643/500000)⟩⟩,
   .regular ⟨.polynomial 1,[9, 171, 33],⟨areaIndex (0,4,9),true,(1681/3125)⟩⟩, .regular ⟨.polynomial 50,[9, 172, 14],⟨areaIndex (0,8,9),true,(407609/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(407609/1000000)⟩, ⟨areaIndex (0,4,9),true,(1681/3125)⟩, ⟨areaIndex (0,3,9),true,(241643/500000)⟩,
   ⟨areaIndex (0,3,4),true,(87297/250000)⟩, ⟨areaIndex (0,2,4),true,(255173/500000)⟩, ⟨areaIndex (2,3,5),true,(707491/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(107641/1000000)⟩, ⟨areaIndex (0,4,8),true,(40797/250000)⟩, ⟨areaIndex (3,7,9),true,(11441/62500)⟩,
   ⟨areaIndex (2,3,7),true,(85649/500000)⟩, ⟨areaIndex (0,7,8),true,(883/5000)⟩, ⟨areaIndex (0,4,7),true,(293579/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 51,[13, 167, 9],⟨areaIndex (1,2,3),true,(99999/250000)⟩⟩, .regular ⟨.polynomial 53,[149, 146, 13],⟨areaIndex (3,4,7),true,(288589/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[150, 16, 143],⟨areaIndex (3,4,9),true,(161703/500000)⟩⟩, .regular ⟨.polynomial 55,[149, 17, 34],⟨areaIndex (3,5,9),true,(451601/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[26, 159, 9, 161, 20],⟨areaIndex (2,3,7),true,(85721/500000)⟩⟩, .regular ⟨.polynomial 5,[192, 3, 8, 172, 135],⟨areaIndex (0,3,7),true,(52837/250000)⟩⟩,
   .regular ⟨.polynomial 7,[188, 152, 184, 11, 141],⟨areaIndex (2,3,8),true,(89071/500000)⟩⟩, .regular ⟨.polynomial 56,[185, 4, 9, 155, 143],⟨areaIndex (3,8,9),true,(1407/10000)⟩⟩,
   .regular ⟨.polynomial 11,[11, 149, 9, 156, 129],⟨areaIndex (0,4,8),true,(82941/500000)⟩⟩, .regular ⟨.polynomial 16,[160, 196, 182, 8, 86, 176, 137],⟨areaIndex (0,2,7),true,(25157/200000)⟩⟩,
   .regular ⟨.polynomial 17,[150, 197, 183, 178, 35, 177, 138],⟨areaIndex (0,5,7),true,(52517/250000)⟩⟩, .regular ⟨.polynomial 18,[32, 178, 166, 34, 168, 179, 143],⟨areaIndex (4,5,7),true,(107331/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(107331/500000)⟩, ⟨areaIndex (0,5,7),true,(52517/250000)⟩, ⟨areaIndex (0,2,7),true,(25157/200000)⟩,
   ⟨areaIndex (0,4,8),true,(82941/500000)⟩, ⟨areaIndex (3,8,9),true,(1407/10000)⟩, ⟨areaIndex (2,3,8),true,(89071/500000)⟩,
   ⟨areaIndex (0,3,7),true,(52837/250000)⟩, ⟨areaIndex (2,3,7),true,(85721/500000)⟩, ⟨areaIndex (3,5,9),true,(451601/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(161703/500000)⟩, ⟨areaIndex (3,4,7),true,(288589/1000000)⟩, ⟨areaIndex (1,2,3),true,(99999/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 21,[40, 45, 158, 16, 190, 33, 138],⟨areaIndex (0,5,8),true,(232007/1000000)⟩⟩, .regular ⟨.polynomial 60,[36, 168, 11, 30, 180, 34, 86],⟨areaIndex (1,4,7),true,(3249/15625)⟩⟩,
   .regular ⟨.polynomial 23,[10, 171, 167, 12, 173, 2, 87],⟨areaIndex (4,7,9),true,(157087/1000000)⟩⟩, .regular ⟨.polynomial 61,[14, 159, 183, 48, 32, 163, 88],⟨areaIndex (1,4,8),true,(182013/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[21, 157, 169, 164, 175, 160, 94],⟨areaIndex (2,4,8),true,(64303/500000)⟩⟩, .regular ⟨.polynomial 57,[205, 25, 16, 190, 204, 168, 155],⟨areaIndex (1,7,9),true,(105037/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[168, 84, 39, 10, 23, 159, 144],⟨areaIndex (5,8,9),true,(226371/1000000)⟩⟩, .regular ⟨.polynomial 59,[9, 30, 176],⟨areaIndex (0,2,4),true,(128091/250000)⟩⟩,
   .regular ⟨.polynomial 26,[198, 11, 168],⟨areaIndex (0,3,4),true,(175941/500000)⟩⟩, .regular ⟨.polynomial 27,[199, 8, 167],⟨areaIndex (0,3,5),true,(418007/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 195, 30],⟨areaIndex (0,3,9),true,(121851/250000)⟩⟩, .regular ⟨.polynomial 29,[34, 196, 8],⟨areaIndex (0,4,9),true,(271833/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(271833/500000)⟩, ⟨areaIndex (0,3,9),true,(121851/250000)⟩, ⟨areaIndex (0,3,5),true,(418007/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(175941/500000)⟩, ⟨areaIndex (0,2,4),true,(128091/250000)⟩, ⟨areaIndex (5,8,9),true,(226371/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(105037/1000000)⟩, ⟨areaIndex (2,4,8),true,(64303/500000)⟩, ⟨areaIndex (1,4,8),true,(182013/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(157087/1000000)⟩, ⟨areaIndex (1,4,7),true,(3249/15625)⟩, ⟨areaIndex (0,5,8),true,(232007/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 30,[13, 197, 164],⟨areaIndex (0,5,9),true,(99017/250000)⟩⟩, .regular ⟨.polynomial 32,[38, 192, 20],⟨areaIndex (1,2,3),true,(20007/50000)⟩⟩,
   .regular ⟨.polynomial 33,[139, 10, 174],⟨areaIndex (1,3,4),true,(436481/1000000)⟩⟩, .regular ⟨.polynomial 62,[13, 9, 12],⟨areaIndex (1,4,9),true,(23503/50000)⟩⟩,
   .regular ⟨.polynomial 34,[21, 11, 176],⟨areaIndex (2,3,4),true,(99937/250000)⟩⟩, .regular ⟨.polynomial 35,[186, 184, 17],⟨areaIndex (2,4,5),true,(200331/500000)⟩⟩,
   .regular ⟨.polynomial 36,[178, 22, 171],⟨areaIndex (3,4,9),true,(3267/10000)⟩⟩, .support 42 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [0, 153] ⟨areaIndex (3,7,9),true,(46551/250000)⟩,
   .regular ⟨.polynomial 43,[6],⟨areaIndex (1,2,5),true,(20007/50000)⟩⟩, .regular ⟨.polynomial 45,[4],⟨areaIndex (2,4,5),false,(150063/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[171, 191, 45, 24, 34, 100, 175],⟨areaIndex (7,8,9),true,(28341/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[171, 183, 26, 213, 220, 202, 21],⟨areaIndex (1,7,8),true,(120729/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(120729/1000000)⟩, ⟨areaIndex (7,8,9),true,(28341/200000)⟩, ⟨areaIndex (2,4,5),false,(150063/250000)⟩,
   ⟨areaIndex (1,2,5),true,(20007/50000)⟩, ⟨areaIndex (3,7,9),true,(46551/250000)⟩, ⟨areaIndex (3,4,9),true,(3267/10000)⟩,
   ⟨areaIndex (2,4,5),true,(200331/500000)⟩, ⟨areaIndex (2,3,4),true,(99937/250000)⟩, ⟨areaIndex (1,4,9),true,(23503/50000)⟩,
   ⟨areaIndex (1,3,4),true,(436481/1000000)⟩, ⟨areaIndex (1,2,3),true,(20007/50000)⟩, ⟨areaIndex (0,5,9),true,(99017/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[172, 184, 27, 214, 13, 5],⟨areaIndex (3,8,9),true,(141993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[170, 177, 210, 26, 225, 4, 207],⟨areaIndex (1,2,7),true,(6877/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[171, 178, 211, 27, 29, 182, 179],⟨areaIndex (4,7,8),true,(103569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[171, 34, 206, 1, 225, 19, 18],⟨areaIndex (0,4,7),true,(297/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[168, 8, 22, 207, 224, 218, 40],⟨areaIndex (0,7,8),true,(90717/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[7, 29, 196, 198, 12, 46],⟨areaIndex (2,3,7),true,(171549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[163, 183, 5, 190, 21, 18],⟨areaIndex (0,4,8),true,(8373/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[164, 184, 6, 191, 1, 200, 194],⟨areaIndex (2,7,8),true,(13461/125000)⟩⟩,
   .regular ⟨.polynomial 46,[0, 189],⟨areaIndex (2,3,5),true,(353769/500000)⟩⟩, .regular ⟨.polynomial 47,[35, 5, 202],⟨areaIndex (0,2,4),true,(103157/200000)⟩⟩,
   .regular ⟨.polynomial 0,[224, 3, 194],⟨areaIndex (0,3,4),true,(17673/50000)⟩⟩, .regular ⟨.polynomial 49,[41, 220, 15],⟨areaIndex (0,3,9),true,(61319/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(61319/125000)⟩, ⟨areaIndex (0,3,4),true,(17673/50000)⟩, ⟨areaIndex (0,2,4),true,(103157/200000)⟩,
   ⟨areaIndex (2,3,5),true,(353769/500000)⟩, ⟨areaIndex (2,7,8),true,(13461/125000)⟩, ⟨areaIndex (0,4,8),true,(8373/50000)⟩,
   ⟨areaIndex (2,3,7),true,(171549/1000000)⟩, ⟨areaIndex (0,7,8),true,(90717/500000)⟩, ⟨areaIndex (0,4,7),true,(297/1000)⟩,
   ⟨areaIndex (4,7,8),true,(103569/1000000)⟩, ⟨areaIndex (1,2,7),true,(6877/50000)⟩, ⟨areaIndex (3,8,9),true,(141993/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 1,[8, 221, 33],⟨areaIndex (0,4,9),true,(547087/1000000)⟩⟩, .regular ⟨.polynomial 50,[8, 222, 14],⟨areaIndex (0,8,9),true,(416139/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[12, 217, 8],⟨areaIndex (1,2,3),true,(402089/1000000)⟩⟩, .regular ⟨.polynomial 63,[15, 33, 16],⟨areaIndex (1,8,9),true,(367471/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[200, 197, 13],⟨areaIndex (3,4,7),true,(289569/1000000)⟩⟩, .regular ⟨.polynomial 54,[201, 16, 194],⟨areaIndex (3,4,9),true,(327993/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[200, 17, 35],⟨areaIndex (3,5,9),true,(115341/250000)⟩⟩, .regular ⟨.polynomial 4,[26, 210, 10, 212, 21],⟨areaIndex (2,3,7),true,(171557/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[243, 3, 9, 223, 186],⟨areaIndex (0,3,7),true,(212477/1000000)⟩⟩, .regular ⟨.polynomial 7,[239, 203, 235, 12, 192],⟨areaIndex (2,3,8),true,(178149/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[236, 4, 10, 206, 194],⟨areaIndex (3,8,9),true,(142767/1000000)⟩⟩, .regular ⟨.polynomial 11,[12, 200, 10, 207, 180],⟨areaIndex (0,4,8),true,(33679/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(33679/200000)⟩, ⟨areaIndex (3,8,9),true,(142767/1000000)⟩, ⟨areaIndex (2,3,8),true,(178149/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(212477/1000000)⟩, ⟨areaIndex (2,3,7),true,(171557/1000000)⟩, ⟨areaIndex (3,5,9),true,(115341/250000)⟩,
   ⟨areaIndex (3,4,9),true,(327993/1000000)⟩, ⟨areaIndex (3,4,7),true,(289569/1000000)⟩, ⟨areaIndex (1,8,9),true,(367471/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(402089/1000000)⟩, ⟨areaIndex (0,8,9),true,(416139/1000000)⟩, ⟨areaIndex (0,4,9),true,(547087/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 16,[211, 247, 233, 9, 137, 227, 188],⟨areaIndex (0,2,7),true,(31519/250000)⟩⟩, .regular ⟨.polynomial 17,[201, 248, 234, 229, 36, 228, 189],⟨areaIndex (0,5,7),true,(210341/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[32, 229, 217, 35, 219, 230, 194],⟨areaIndex (4,5,7),true,(216259/1000000)⟩⟩, .regular ⟨.polynomial 21,[41, 46, 209, 17, 241, 33, 189],⟨areaIndex (0,5,8),true,(235993/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[37, 219, 11, 31, 231, 34, 137],⟨areaIndex (1,4,7),true,(42717/200000)⟩⟩, .regular ⟨.polynomial 64,[206, 233, 13, 215, 37, 211, 143],⟨areaIndex (1,4,8),true,(36989/200000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 223, 219, 13, 225, 3, 139],⟨areaIndex (4,7,9),true,(79277/500000)⟩⟩, .regular ⟨.polynomial 25,[22, 208, 220, 215, 226, 211, 145],⟨areaIndex (2,4,8),true,(32153/250000)⟩⟩,
   .regular ⟨.polynomial 57,[256, 36, 17, 241, 255, 219, 206],⟨areaIndex (1,7,9),true,(52799/500000)⟩⟩, .regular ⟨.polynomial 58,[219, 135, 39, 10, 24, 210, 195],⟨areaIndex (5,8,9),true,(228343/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[9, 30, 227],⟨areaIndex (0,2,4),true,(129019/250000)⟩⟩, .regular ⟨.polynomial 26,[249, 11, 219],⟨areaIndex (0,3,4),true,(70879/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(70879/200000)⟩, ⟨areaIndex (0,2,4),true,(129019/250000)⟩, ⟨areaIndex (5,8,9),true,(228343/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(52799/500000)⟩, ⟨areaIndex (2,4,8),true,(32153/250000)⟩, ⟨areaIndex (4,7,9),true,(79277/500000)⟩,
   ⟨areaIndex (1,4,8),true,(36989/200000)⟩, ⟨areaIndex (1,4,7),true,(42717/200000)⟩, ⟨areaIndex (0,5,8),true,(235993/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(216259/1000000)⟩, ⟨areaIndex (0,5,7),true,(210341/1000000)⟩, ⟨areaIndex (0,2,7),true,(31519/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 27,[250, 8, 218],⟨areaIndex (0,3,5),true,(421993/1000000)⟩⟩, .regular ⟨.polynomial 28,[16, 246, 41],⟨areaIndex (0,3,9),true,(491681/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[34, 247, 7],⟨areaIndex (0,4,9),true,(274277/500000)⟩⟩, .regular ⟨.polynomial 30,[13, 248, 215],⟨areaIndex (0,5,9),true,(396341/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[38, 243, 20],⟨areaIndex (1,2,3),true,(402097/1000000)⟩⟩, .regular ⟨.polynomial 33,[190, 11, 225],⟨areaIndex (1,3,4),true,(439413/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[13, 9, 11],⟨areaIndex (1,4,9),true,(477737/1000000)⟩⟩, .regular ⟨.polynomial 34,[21, 11, 227],⟨areaIndex (2,3,4),true,(399761/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[237, 235, 17],⟨areaIndex (2,4,5),true,(402259/1000000)⟩⟩, .regular ⟨.polynomial 36,[229, 22, 222],⟨areaIndex (3,4,9),true,(328767/1000000)⟩⟩,
   .support 42 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [0, 204] ⟨areaIndex (3,7,9),true,(93691/500000)⟩, .regular ⟨.polynomial 43,[6],⟨areaIndex (1,2,5),true,(402097/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(402097/1000000)⟩, ⟨areaIndex (3,7,9),true,(93691/500000)⟩, ⟨areaIndex (3,4,9),true,(328767/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(402259/1000000)⟩, ⟨areaIndex (2,3,4),true,(399761/1000000)⟩, ⟨areaIndex (1,4,9),true,(477737/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(439413/1000000)⟩, ⟨areaIndex (1,2,3),true,(402097/1000000)⟩, ⟨areaIndex (0,5,9),true,(396341/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(274277/500000)⟩, ⟨areaIndex (0,3,9),true,(491681/1000000)⟩, ⟨areaIndex (0,3,5),true,(421993/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 45,[4],⟨areaIndex (2,4,5),false,(600239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[222, 242, 45, 24, 35, 151, 226],⟨areaIndex (7,8,9),true,(142849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[222, 234, 26, 264, 271, 253, 21],⟨areaIndex (1,7,8),true,(60857/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[223, 235, 27, 265, 13, 5],⟨areaIndex (3,8,9),true,(143099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[221, 228, 261, 26, 276, 4, 258],⟨areaIndex (1,2,7),true,(137823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[222, 229, 262, 27, 29, 233, 230],⟨areaIndex (4,7,8),true,(103933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[222, 34, 257, 1, 276, 19, 18],⟨areaIndex (0,4,7),true,(149043/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[219, 8, 22, 258, 275, 269, 41],⟨areaIndex (0,7,8),true,(36581/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[7, 29, 247, 249, 12, 47],⟨areaIndex (2,3,7),true,(171563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[214, 234, 5, 241, 21, 18],⟨areaIndex (0,4,8),true,(42211/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[215, 235, 6, 242, 1, 251, 245],⟨areaIndex (2,7,8),true,(10769/100000)⟩⟩, .regular ⟨.polynomial 46,[0, 240],⟨areaIndex (2,3,5),true,(35377/50000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(35377/50000)⟩, ⟨areaIndex (2,7,8),true,(10769/100000)⟩, ⟨areaIndex (0,4,8),true,(42211/250000)⟩,
   ⟨areaIndex (2,3,7),true,(171563/1000000)⟩, ⟨areaIndex (0,7,8),true,(36581/200000)⟩, ⟨areaIndex (0,4,7),true,(149043/500000)⟩,
   ⟨areaIndex (4,7,8),true,(103933/1000000)⟩, ⟨areaIndex (1,2,7),true,(137823/1000000)⟩, ⟨areaIndex (3,8,9),true,(143099/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(60857/500000)⟩, ⟨areaIndex (7,8,9),true,(142849/1000000)⟩, ⟨areaIndex (2,4,5),false,(600239/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 47,[35, 5, 253],⟨areaIndex (0,2,4),true,(258581/500000)⟩⟩, .regular ⟨.polynomial 0,[275, 3, 245],⟨areaIndex (0,3,4),true,(88711/250000)⟩⟩,
   .regular ⟨.polynomial 49,[41, 271, 15],⟨areaIndex (0,3,9),true,(492859/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 272, 32],⟨areaIndex (0,4,9),true,(13741/25000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 273, 14],⟨areaIndex (0,8,9),true,(209377/500000)⟩⟩, .regular ⟨.polynomial 51,[12, 268, 8],⟨areaIndex (1,2,3),true,(201193/500000)⟩⟩,
   .regular ⟨.polynomial 63,[15, 33, 16],⟨areaIndex (1,8,9),true,(370161/1000000)⟩⟩, .regular ⟨.polynomial 53,[251, 248, 13],⟨areaIndex (3,4,7),true,(289933/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[252, 16, 245],⟨areaIndex (3,4,9),true,(329099/1000000)⟩⟩, .regular ⟨.polynomial 55,[251, 17, 35],⟨areaIndex (3,5,9),true,(232221/500000)⟩⟩,
   .regular ⟨.polynomial 5,[293, 2, 8, 273, 236],⟨areaIndex (0,3,7),true,(212869/1000000)⟩⟩, .regular ⟨.polynomial 7,[289, 253, 285, 11, 242],⟨areaIndex (2,3,8),true,(3563/20000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(3563/20000)⟩, ⟨areaIndex (0,3,7),true,(212869/1000000)⟩, ⟨areaIndex (3,5,9),true,(232221/500000)⟩,
   ⟨areaIndex (3,4,9),true,(329099/1000000)⟩, ⟨areaIndex (3,4,7),true,(289933/1000000)⟩, ⟨areaIndex (1,8,9),true,(370161/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(201193/500000)⟩, ⟨areaIndex (0,8,9),true,(209377/500000)⟩, ⟨areaIndex (0,4,9),true,(13741/25000)⟩,
   ⟨areaIndex (0,3,9),true,(492859/1000000)⟩, ⟨areaIndex (0,3,4),true,(88711/250000)⟩, ⟨areaIndex (0,2,4),true,(258581/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 56,[286, 3, 9, 256, 244],⟨areaIndex (3,8,9),true,(143363/1000000)⟩⟩, .regular ⟨.polynomial 11,[11, 250, 9, 257, 230],⟨areaIndex (0,4,8),true,(169131/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[261, 297, 283, 8, 187, 277, 238],⟨areaIndex (0,2,7),true,(63059/500000)⟩⟩, .regular ⟨.polynomial 17,[251, 298, 284, 279, 35, 278, 239],⟨areaIndex (0,5,7),true,(210379/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[31, 279, 267, 34, 269, 280, 244],⟨areaIndex (4,5,7),true,(21689/100000)⟩⟩, .regular ⟨.polynomial 21,[40, 45, 259, 16, 291, 32, 239],⟨areaIndex (0,5,8),true,(237337/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[36, 269, 10, 30, 281, 33, 187],⟨areaIndex (1,4,7),true,(53709/250000)⟩⟩, .regular ⟨.polynomial 64,[256, 283, 12, 265, 36, 261, 193],⟨areaIndex (1,4,8),true,(9309/50000)⟩⟩,
   .regular ⟨.polynomial 23,[10, 273, 269, 12, 275, 3, 189],⟨areaIndex (4,7,9),true,(79523/500000)⟩⟩, .regular ⟨.polynomial 57,[305, 34, 15, 290, 304, 268, 255],⟨areaIndex (1,7,9),true,(26439/250000)⟩⟩,
   .regular ⟨.polynomial 58,[268, 184, 37, 9, 22, 259, 244],⟨areaIndex (5,8,9),true,(114569/500000)⟩⟩, .regular ⟨.polynomial 59,[8, 28, 276],⟨areaIndex (0,2,4),true,(129301/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(129301/250000)⟩, ⟨areaIndex (5,8,9),true,(114569/500000)⟩, ⟨areaIndex (1,7,9),true,(26439/250000)⟩,
   ⟨areaIndex (4,7,9),true,(79523/500000)⟩, ⟨areaIndex (1,4,8),true,(9309/50000)⟩, ⟨areaIndex (1,4,7),true,(53709/250000)⟩,
   ⟨areaIndex (0,5,8),true,(237337/1000000)⟩, ⟨areaIndex (4,5,7),true,(21689/100000)⟩, ⟨areaIndex (0,5,7),true,(210379/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(63059/500000)⟩, ⟨areaIndex (0,4,8),true,(169131/1000000)⟩, ⟨areaIndex (3,8,9),true,(143363/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 26,[298, 10, 268],⟨areaIndex (0,3,4),true,(355131/1000000)⟩⟩, .regular ⟨.polynomial 27,[299, 7, 267],⟨areaIndex (0,3,5),true,(423337/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 295, 39],⟨areaIndex (0,3,9),true,(493251/1000000)⟩⟩, .regular ⟨.polynomial 29,[32, 296, 6],⟨areaIndex (0,4,9),true,(137533/250000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 297, 264],⟨areaIndex (0,5,9),true,(396379/1000000)⟩⟩, .regular ⟨.polynomial 33,[238, 9, 273],⟨areaIndex (1,3,4),true,(55081/125000)⟩⟩,
   .regular ⟨.polynomial 62,[11, 8, 9],⟨areaIndex (1,4,9),true,(239819/500000)⟩⟩, .regular ⟨.polynomial 34,[19, 59, 275],⟨areaIndex (2,3,4),true,(199881/500000)⟩⟩,
   .regular ⟨.polynomial 35,[285, 283, 15],⟨areaIndex (2,4,5),true,(40289/100000)⟩⟩, .regular ⟨.polynomial 36,[277, 20, 270],⟨areaIndex (3,4,9),true,(329363/1000000)⟩⟩,
   .support 42 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [0, 252] ⟨areaIndex (3,7,9),true,(93861/500000)⟩, .regular ⟨.polynomial 43,[29],⟨areaIndex (1,2,5),true,(201193/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(201193/500000)⟩, ⟨areaIndex (3,7,9),true,(93861/500000)⟩, ⟨areaIndex (3,4,9),true,(329363/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(40289/100000)⟩, ⟨areaIndex (2,3,4),true,(199881/500000)⟩, ⟨areaIndex (1,4,9),true,(239819/500000)⟩,
   ⟨areaIndex (1,3,4),true,(55081/125000)⟩, ⟨areaIndex (0,5,9),true,(396379/1000000)⟩, ⟨areaIndex (0,4,9),true,(137533/250000)⟩,
   ⟨areaIndex (0,3,9),true,(493251/1000000)⟩, ⟨areaIndex (0,3,5),true,(423337/1000000)⟩, ⟨areaIndex (0,3,4),true,(355131/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 45,[4],⟨areaIndex (2,4,5),false,(300119/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[270, 290, 42, 22, 32, 199, 274],⟨areaIndex (7,8,9),true,(143201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[270, 282, 24, 312, 319, 301, 19],⟨areaIndex (1,7,8),true,(30483/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[271, 283, 25, 313, 12, 5],⟨areaIndex (3,8,9),true,(143477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[269, 276, 309, 24, 324, 4, 306],⟨areaIndex (1,2,7),true,(27573/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[270, 277, 310, 25, 27, 281, 278],⟨areaIndex (4,7,8),true,(2601/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[270, 45, 305, 1, 324, 18, 17],⟨areaIndex (0,4,7),true,(298403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[267, 8, 21, 306, 323, 317, 38],⟨areaIndex (0,7,8),true,(183351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[261, 281, 4, 288, 19, 16],⟨areaIndex (0,4,8),true,(169277/1000000)⟩⟩, .regular ⟨.polynomial 47,[30, 2, 298],⟨areaIndex (0,2,4),true,(517521/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[320, 1, 290],⟨areaIndex (0,3,4),true,(355277/1000000)⟩⟩, .regular ⟨.polynomial 49,[36, 316, 12],⟨areaIndex (0,3,9),true,(493591/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(493591/1000000)⟩, ⟨areaIndex (0,3,4),true,(355277/1000000)⟩, ⟨areaIndex (0,2,4),true,(517521/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(169277/1000000)⟩, ⟨areaIndex (0,7,8),true,(183351/1000000)⟩, ⟨areaIndex (0,4,7),true,(298403/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(2601/25000)⟩, ⟨areaIndex (1,2,7),true,(27573/200000)⟩, ⟨areaIndex (3,8,9),true,(143477/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(30483/250000)⟩, ⟨areaIndex (7,8,9),true,(143201/1000000)⟩, ⟨areaIndex (2,4,5),false,(300119/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 1,[5, 317, 27],⟨areaIndex (0,4,9),true,(550449/1000000)⟩⟩, .regular ⟨.polynomial 50,[5, 318, 11],⟨areaIndex (0,8,9),true,(13111/31250)⟩⟩,
   .regular ⟨.polynomial 51,[9, 313, 53],⟨areaIndex (1,2,3),true,(100607/250000)⟩⟩, .regular ⟨.polynomial 63,[12, 29, 13],⟨areaIndex (1,8,9),true,(370889/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[296, 293, 10],⟨areaIndex (3,4,7),true,(7251/25000)⟩⟩, .regular ⟨.polynomial 54,[297, 13, 290],⟨areaIndex (3,4,9),true,(329477/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[296, 14, 31],⟨areaIndex (3,5,9),true,(93123/200000)⟩⟩, .regular ⟨.polynomial 5,[338, 2, 8, 318, 281],⟨areaIndex (0,3,7),true,(53247/250000)⟩⟩,
   .regular ⟨.polynomial 56,[330, 2, 8, 300, 288],⟨areaIndex (3,8,9),true,(35889/250000)⟩⟩, .regular ⟨.polynomial 11,[10, 294, 8, 301, 274],⟨areaIndex (0,4,8),true,(169363/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[305, 341, 327, 7, 231, 321, 282],⟨areaIndex (0,2,7),true,(31531/250000)⟩⟩, .regular ⟨.polynomial 17,[295, 342, 328, 323, 30, 322, 283],⟨areaIndex (0,5,7),true,(42077/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(42077/200000)⟩, ⟨areaIndex (0,2,7),true,(31531/250000)⟩, ⟨areaIndex (0,4,8),true,(169363/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(35889/250000)⟩, ⟨areaIndex (0,3,7),true,(53247/250000)⟩, ⟨areaIndex (3,5,9),true,(93123/200000)⟩,
   ⟨areaIndex (3,4,9),true,(329477/1000000)⟩, ⟨areaIndex (3,4,7),true,(7251/25000)⟩, ⟨areaIndex (1,8,9),true,(370889/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(100607/250000)⟩, ⟨areaIndex (0,8,9),true,(13111/31250)⟩, ⟨areaIndex (0,4,9),true,(550449/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 18,[27, 323, 311, 30, 313, 324, 288],⟨areaIndex (4,5,7),true,(4343/20000)⟩⟩, .regular ⟨.polynomial 21,[35, 89, 303, 15, 335, 28, 283],⟨areaIndex (0,5,8),true,(237787/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[32, 313, 9, 26, 325, 29, 231],⟨areaIndex (1,4,7),true,(215167/1000000)⟩⟩, .regular ⟨.polynomial 64,[300, 327, 11, 309, 32, 305, 237],⟨areaIndex (1,4,8),true,(186493/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[9, 317, 313, 11, 319, 3, 233],⟨areaIndex (4,7,9),true,(79613/500000)⟩⟩, .regular ⟨.polynomial 57,[349, 30, 14, 334, 348, 312, 299],⟨areaIndex (1,7,9),true,(105797/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[312, 228, 33, 9, 66, 303, 288],⟨areaIndex (5,8,9),true,(229423/1000000)⟩⟩, .regular ⟨.polynomial 59,[8, 24, 320],⟨areaIndex (0,2,4),true,(517527/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[342, 10, 312],⟨areaIndex (0,3,4),true,(355363/1000000)⟩⟩, .regular ⟨.polynomial 27,[343, 7, 311],⟨areaIndex (0,3,5),true,(423787/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[14, 339, 35],⟨areaIndex (0,3,9),true,(49371/100000)⟩⟩, .regular ⟨.polynomial 29,[28, 340, 6],⟨areaIndex (0,4,9),true,(550629/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(550629/1000000)⟩, ⟨areaIndex (0,3,9),true,(49371/100000)⟩, ⟨areaIndex (0,3,5),true,(423787/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(355363/1000000)⟩, ⟨areaIndex (0,2,4),true,(517527/1000000)⟩, ⟨areaIndex (5,8,9),true,(229423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(105797/1000000)⟩, ⟨areaIndex (4,7,9),true,(79613/500000)⟩, ⟨areaIndex (1,4,8),true,(186493/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(215167/1000000)⟩, ⟨areaIndex (0,5,8),true,(237787/1000000)⟩, ⟨areaIndex (4,5,7),true,(4343/20000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 33,[281, 8, 316],⟨areaIndex (1,3,4),true,(440961/1000000)⟩⟩, .regular ⟨.polynomial 62,[10, 7, 8],⟨areaIndex (1,4,9),true,(48019/100000)⟩⟩,
   .regular ⟨.polynomial 35,[327, 325, 13],⟨areaIndex (2,4,5),true,(8063/20000)⟩⟩, .regular ⟨.polynomial 36,[319, 18, 312],⟨areaIndex (3,4,9),true,(82389/250000)⟩⟩,
   .support 42 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [0, 294] ⟨areaIndex (3,7,9),true,(23479/125000)⟩, .regular ⟨.polynomial 43,[26],⟨areaIndex (1,2,5),true,(100607/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[311, 331, 35, 19, 28, 240, 315],⟨areaIndex (7,8,9),true,(35827/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[311, 323, 21, 353, 360, 342, 16],⟨areaIndex (1,7,8),true,(12199/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[312, 324, 22, 354, 9, 4],⟨areaIndex (3,8,9),true,(143591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[310, 317, 350, 21, 365, 3, 347],⟨areaIndex (1,2,7),true,(137871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[311, 318, 351, 22, 24, 322, 319],⟨areaIndex (4,7,8),true,(104073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[311, 86, 346, 1, 365, 15, 14],⟨areaIndex (0,4,7),true,(298497/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(298497/1000000)⟩, ⟨areaIndex (4,7,8),true,(104073/1000000)⟩, ⟨areaIndex (1,2,7),true,(137871/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(143591/1000000)⟩, ⟨areaIndex (1,7,8),true,(12199/100000)⟩, ⟨areaIndex (7,8,9),true,(35827/250000)⟩,
   ⟨areaIndex (1,2,5),true,(100607/250000)⟩, ⟨areaIndex (3,7,9),true,(23479/125000)⟩, ⟨areaIndex (3,4,9),true,(82389/250000)⟩,
   ⟨areaIndex (2,4,5),true,(8063/20000)⟩, ⟨areaIndex (1,4,9),true,(48019/100000)⟩, ⟨areaIndex (1,3,4),true,(440961/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[308, 7, 18, 347, 364, 358, 34],⟨areaIndex (0,7,8),true,(2867/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[302, 322, 4, 329, 16, 13],⟨areaIndex (0,4,8),true,(169413/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[27, 2, 339],⟨areaIndex (0,2,4),true,(517621/1000000)⟩⟩, .regular ⟨.polynomial 0,[361, 1, 331],⟨areaIndex (0,3,4),true,(355413/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[32, 357, 11],⟨areaIndex (0,3,9),true,(24691/50000)⟩⟩, .regular ⟨.polynomial 1,[5, 358, 24],⟨areaIndex (0,4,9),true,(550723/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[5, 359, 11],⟨areaIndex (0,8,9),true,(104949/250000)⟩⟩, .regular ⟨.polynomial 51,[9, 354, 94],⟨areaIndex (1,2,3),true,(201217/500000)⟩⟩,
   .regular ⟨.polynomial 63,[12, 26, 13],⟨areaIndex (1,8,9),true,(74219/200000)⟩⟩, .regular ⟨.polynomial 53,[337, 334, 10],⟨areaIndex (3,4,7),true,(290073/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[338, 13, 331],⟨areaIndex (3,4,9),true,(329591/1000000)⟩⟩, .regular ⟨.polynomial 55,[337, 14, 28],⟨areaIndex (3,5,9),true,(233007/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(233007/500000)⟩, ⟨areaIndex (3,4,9),true,(329591/1000000)⟩, ⟨areaIndex (3,4,7),true,(290073/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(74219/200000)⟩, ⟨areaIndex (1,2,3),true,(201217/500000)⟩, ⟨areaIndex (0,8,9),true,(104949/250000)⟩,
   ⟨areaIndex (0,4,9),true,(550723/1000000)⟩, ⟨areaIndex (0,3,9),true,(24691/50000)⟩, ⟨areaIndex (0,3,4),true,(355413/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(517621/1000000)⟩, ⟨areaIndex (0,4,8),true,(169413/1000000)⟩, ⟨areaIndex (0,7,8),true,(2867/15625)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 5,[379, 2, 8, 359, 322],⟨areaIndex (0,3,7),true,(8521/40000)⟩⟩, .regular ⟨.polynomial 56,[371, 2, 8, 341, 329],⟨areaIndex (3,8,9),true,(2244/15625)⟩⟩,
   .regular ⟨.polynomial 11,[10, 335, 8, 342, 315],⟨areaIndex (0,4,8),true,(1059/6250)⟩⟩, .regular ⟨.polynomial 18,[24, 362, 350, 26, 352, 363, 327],⟨areaIndex (4,5,7),true,(21723/100000)⟩⟩,
   .regular ⟨.polynomial 21,[30, 128, 342, 13, 374, 25, 322],⟨areaIndex (0,5,8),true,(118971/500000)⟩⟩, .regular ⟨.polynomial 60,[28, 352, 7, 23, 364, 26, 270],⟨areaIndex (1,4,7),true,(107627/500000)⟩⟩,
   .regular ⟨.polynomial 64,[339, 366, 9, 348, 28, 344, 276],⟨areaIndex (1,4,8),true,(186583/1000000)⟩⟩, .regular ⟨.polynomial 23,[7, 356, 352, 9, 358, 3, 272],⟨areaIndex (4,7,9),true,(31857/200000)⟩⟩,
   .regular ⟨.polynomial 57,[388, 27, 12, 373, 387, 351, 338],⟨areaIndex (1,7,9),true,(105809/1000000)⟩⟩, .regular ⟨.polynomial 58,[351, 267, 30, 7, 105, 342, 327],⟨areaIndex (5,8,9),true,(28691/125000)⟩⟩,
   .regular ⟨.polynomial 26,[380, 7, 350],⟨areaIndex (0,3,4),true,(4443/12500)⟩⟩, .regular ⟨.polynomial 27,[381, 6, 349],⟨areaIndex (0,3,5),true,(211971/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(211971/500000)⟩, ⟨areaIndex (0,3,4),true,(4443/12500)⟩, ⟨areaIndex (5,8,9),true,(28691/125000)⟩,
   ⟨areaIndex (1,7,9),true,(105809/1000000)⟩, ⟨areaIndex (4,7,9),true,(31857/200000)⟩, ⟨areaIndex (1,4,8),true,(186583/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(107627/500000)⟩, ⟨areaIndex (0,5,8),true,(118971/500000)⟩, ⟨areaIndex (4,5,7),true,(21723/100000)⟩,
   ⟨areaIndex (0,4,8),true,(1059/6250)⟩, ⟨areaIndex (3,8,9),true,(2244/15625)⟩, ⟨areaIndex (0,3,7),true,(8521/40000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 28,[11, 377, 31],⟨areaIndex (0,3,9),true,(493857/1000000)⟩⟩, .regular ⟨.polynomial 29,[25, 378, 5],⟨areaIndex (0,4,9),true,(275391/500000)⟩⟩,
   .regular ⟨.polynomial 33,[319, 7, 354],⟨areaIndex (1,3,4),true,(441051/1000000)⟩⟩, .regular ⟨.polynomial 62,[9, 6, 7],⟨areaIndex (1,4,9),true,(120087/250000)⟩⟩,
   .regular ⟨.polynomial 35,[365, 363, 12],⟨areaIndex (2,4,5),true,(40323/100000)⟩⟩, .regular ⟨.polynomial 36,[357, 15, 350],⟨areaIndex (3,4,9),true,(20601/62500)⟩⟩,
   .support 42 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [0, 332] ⟨areaIndex (3,7,9),true,(93933/500000)⟩, .regular ⟨.polynomial 43,[23],⟨areaIndex (1,2,5),true,(201217/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[349, 369, 32, 57, 25, 278, 353],⟨areaIndex (7,8,9),true,(143341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[349, 361, 18, 391, 398, 380, 15],⟨areaIndex (1,7,8),true,(24401/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[350, 362, 19, 392, 9, 4],⟨areaIndex (3,8,9),true,(143627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[348, 355, 388, 59, 403, 3, 385],⟨areaIndex (1,2,7),true,(8617/62500)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(8617/62500)⟩, ⟨areaIndex (3,8,9),true,(143627/1000000)⟩, ⟨areaIndex (1,7,8),true,(24401/200000)⟩,
   ⟨areaIndex (7,8,9),true,(143341/1000000)⟩, ⟨areaIndex (1,2,5),true,(201217/500000)⟩, ⟨areaIndex (3,7,9),true,(93933/500000)⟩,
   ⟨areaIndex (3,4,9),true,(20601/62500)⟩, ⟨areaIndex (2,4,5),true,(40323/100000)⟩, ⟨areaIndex (1,4,9),true,(120087/250000)⟩,
   ⟨areaIndex (1,3,4),true,(441051/1000000)⟩, ⟨areaIndex (0,4,9),true,(275391/500000)⟩, ⟨areaIndex (0,3,9),true,(493857/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[349, 356, 389, 60, 21, 360, 357],⟨areaIndex (4,7,8),true,(20817/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[349, 124, 384, 1, 403, 34, 14],⟨areaIndex (0,4,7),true,(149263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[346, 7, 17, 385, 402, 396, 31],⟨areaIndex (0,7,8),true,(18353/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[340, 360, 4, 367, 16, 13],⟨areaIndex (0,4,8),true,(10591/62500)⟩⟩,
   .regular ⟨.polynomial 47,[65, 2, 377],⟨areaIndex (0,2,4),true,(10353/20000)⟩⟩, .regular ⟨.polynomial 0,[399, 1, 369],⟨areaIndex (0,3,4),true,(5554/15625)⟩⟩,
   .regular ⟨.polynomial 49,[29, 395, 11],⟨areaIndex (0,3,9),true,(493891/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 396, 23],⟨areaIndex (0,4,9),true,(550811/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[5, 397, 11],⟨areaIndex (0,8,9),true,(419871/1000000)⟩⟩, .regular ⟨.polynomial 51,[9, 392, 132],⟨areaIndex (1,2,3),true,(80487/200000)⟩⟩,
   .regular ⟨.polynomial 63,[12, 25, 13],⟨areaIndex (1,8,9),true,(74231/200000)⟩⟩, .regular ⟨.polynomial 53,[375, 372, 10],⟨areaIndex (3,4,7),true,(58017/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(58017/200000)⟩, ⟨areaIndex (1,8,9),true,(74231/200000)⟩, ⟨areaIndex (1,2,3),true,(80487/200000)⟩,
   ⟨areaIndex (0,8,9),true,(419871/1000000)⟩, ⟨areaIndex (0,4,9),true,(550811/1000000)⟩, ⟨areaIndex (0,3,9),true,(493891/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(5554/15625)⟩, ⟨areaIndex (0,2,4),true,(10353/20000)⟩, ⟨areaIndex (0,4,8),true,(10591/62500)⟩,
   ⟨areaIndex (0,7,8),true,(18353/100000)⟩, ⟨areaIndex (0,4,7),true,(149263/500000)⟩, ⟨areaIndex (4,7,8),true,(20817/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 54,[376, 13, 369],⟨areaIndex (3,4,9),true,(329627/1000000)⟩⟩, .regular ⟨.polynomial 55,[375, 14, 27],⟨areaIndex (3,5,9),true,(93231/200000)⟩⟩,
   .regular ⟨.polynomial 5,[417, 2, 8, 397, 360],⟨areaIndex (0,3,7),true,(106519/500000)⟩⟩, .regular ⟨.polynomial 56,[409, 2, 8, 379, 367],⟨areaIndex (3,8,9),true,(28727/200000)⟩⟩,
   .regular ⟨.polynomial 11,[10, 373, 8, 380, 353],⟨areaIndex (0,4,8),true,(33893/200000)⟩⟩, .regular ⟨.polynomial 16,[384, 420, 406, 7, 310, 400, 361],⟨areaIndex (0,2,7),true,(1009/8000)⟩⟩,
   .regular ⟨.polynomial 18,[25, 401, 389, 27, 391, 402, 366],⟨areaIndex (4,5,7),true,(108627/500000)⟩⟩, .regular ⟨.polynomial 21,[31, 167, 381, 14, 413, 26, 361],⟨areaIndex (0,5,8),true,(237993/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[29, 391, 8, 24, 403, 27, 309],⟨areaIndex (1,4,7),true,(215279/1000000)⟩⟩, .regular ⟨.polynomial 64,[378, 405, 10, 387, 29, 383, 315],⟨areaIndex (1,4,8),true,(186609/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 395, 391, 10, 397, 3, 311],⟨areaIndex (4,7,9),true,(79653/500000)⟩⟩, .regular ⟨.polynomial 57,[427, 28, 13, 412, 426, 390, 377],⟨areaIndex (1,7,9),true,(105813/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(105813/1000000)⟩, ⟨areaIndex (4,7,9),true,(79653/500000)⟩, ⟨areaIndex (1,4,8),true,(186609/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(215279/1000000)⟩, ⟨areaIndex (0,5,8),true,(237993/1000000)⟩, ⟨areaIndex (4,5,7),true,(108627/500000)⟩,
   ⟨areaIndex (0,2,7),true,(1009/8000)⟩, ⟨areaIndex (0,4,8),true,(33893/200000)⟩, ⟨areaIndex (3,8,9),true,(28727/200000)⟩,
   ⟨areaIndex (0,3,7),true,(106519/500000)⟩, ⟨areaIndex (3,5,9),true,(93231/200000)⟩, ⟨areaIndex (3,4,9),true,(329627/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 58,[390, 306, 31, 8, 144, 381, 366],⟨areaIndex (5,8,9),true,(5739/25000)⟩⟩, .regular ⟨.polynomial 59,[7, 23, 398],⟨areaIndex (0,2,4),true,(517651/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[420, 9, 390],⟨areaIndex (0,3,4),true,(71093/200000)⟩⟩, .regular ⟨.polynomial 27,[421, 7, 389],⟨areaIndex (0,3,5),true,(423993/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[13, 417, 33],⟨areaIndex (0,3,9),true,(30869/62500)⟩⟩, .regular ⟨.polynomial 29,[27, 418, 6],⟨areaIndex (0,4,9),true,(34427/62500)⟩⟩,
   .regular ⟨.polynomial 33,[359, 8, 394],⟨areaIndex (1,3,4),true,(441077/1000000)⟩⟩, .regular ⟨.polynomial 62,[10, 7, 8],⟨areaIndex (1,4,9),true,(240199/500000)⟩⟩,
   .regular ⟨.polynomial 35,[405, 403, 13],⟨areaIndex (2,4,5),true,(201627/500000)⟩⟩, .regular ⟨.polynomial 36,[397, 17, 390],⟨areaIndex (3,4,9),true,(65927/200000)⟩⟩,
   .support 42 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [0, 372] ⟨areaIndex (3,7,9),true,(187877/1000000)⟩, .regular ⟨.polynomial 43,[25],⟨areaIndex (1,2,5),true,(80487/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(80487/200000)⟩, ⟨areaIndex (3,7,9),true,(187877/1000000)⟩, ⟨areaIndex (3,4,9),true,(65927/200000)⟩,
   ⟨areaIndex (2,4,5),true,(201627/500000)⟩, ⟨areaIndex (1,4,9),true,(240199/500000)⟩, ⟨areaIndex (1,3,4),true,(441077/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(34427/62500)⟩, ⟨areaIndex (0,3,9),true,(30869/62500)⟩, ⟨areaIndex (0,3,5),true,(423993/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(71093/200000)⟩, ⟨areaIndex (0,2,4),true,(517651/1000000)⟩, ⟨areaIndex (5,8,9),true,(5739/25000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[389, 409, 34, 18, 27, 318, 393],⟨areaIndex (7,8,9),true,(143351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[389, 401, 20, 431, 438, 420, 16],⟨areaIndex (1,7,8),true,(12201/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[390, 402, 21, 432, 9, 4],⟨areaIndex (3,8,9),true,(71819/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[388, 395, 428, 99, 22, 399, 396],⟨areaIndex (4,7,8),true,(13011/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[388, 163, 423, 40, 442, 14, 13],⟨areaIndex (0,4,7),true,(37317/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[378, 398, 2, 405, 14, 11],⟨areaIndex (0,4,8),true,(16947/100000)⟩⟩,
   .regular ⟨.polynomial 47,[24, 1, 415],⟨areaIndex (0,2,4),true,(517661/1000000)⟩⟩, .regular ⟨.polynomial 0,[437, 1, 407],⟨areaIndex (0,3,4),true,(35547/100000)⟩⟩,
   .regular ⟨.polynomial 49,[29, 433, 9],⟨areaIndex (0,3,9),true,(98783/200000)⟩⟩, .regular ⟨.polynomial 1,[4, 434, 22],⟨areaIndex (0,4,9),true,(275421/500000)⟩⟩,
   .regular ⟨.polynomial 63,[8, 22, 9],⟨areaIndex (1,8,9),true,(185587/500000)⟩⟩, .regular ⟨.polynomial 53,[411, 408, 7],⟨areaIndex (3,4,7),true,(36261/125000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(36261/125000)⟩, ⟨areaIndex (1,8,9),true,(185587/500000)⟩, ⟨areaIndex (0,4,9),true,(275421/500000)⟩,
   ⟨areaIndex (0,3,9),true,(98783/200000)⟩, ⟨areaIndex (0,3,4),true,(35547/100000)⟩, ⟨areaIndex (0,2,4),true,(517661/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(16947/100000)⟩, ⟨areaIndex (0,4,7),true,(37317/125000)⟩, ⟨areaIndex (4,7,8),true,(13011/125000)⟩,
   ⟨areaIndex (3,8,9),true,(71819/500000)⟩, ⟨areaIndex (1,7,8),true,(12201/100000)⟩, ⟨areaIndex (7,8,9),true,(143351/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 54,[412, 9, 405],⟨areaIndex (3,4,9),true,(164819/500000)⟩⟩, .regular ⟨.polynomial 55,[411, 10, 24],⟨areaIndex (3,5,9),true,(233099/500000)⟩⟩,
   .regular ⟨.polynomial 5,[453, 2, 6, 433, 396],⟨areaIndex (0,3,7),true,(213041/1000000)⟩⟩, .regular ⟨.polynomial 56,[445, 2, 6, 415, 403],⟨areaIndex (3,8,9),true,(143641/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[8, 409, 6, 416, 389],⟨areaIndex (0,4,8),true,(169473/1000000)⟩⟩, .regular ⟨.polynomial 18,[20, 436, 424, 22, 426, 437, 401],⟨areaIndex (4,5,7),true,(217261/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[26, 202, 416, 11, 448, 21, 396],⟨areaIndex (0,5,8),true,(23801/100000)⟩⟩, .regular ⟨.polynomial 60,[24, 426, 7, 19, 438, 22, 344],⟨areaIndex (1,4,7),true,(43057/200000)⟩⟩,
   .regular ⟨.polynomial 64,[413, 440, 9, 422, 24, 418, 350],⟨areaIndex (1,4,8),true,(186617/1000000)⟩⟩, .regular ⟨.polynomial 23,[7, 430, 426, 9, 432, 3, 346],⟨areaIndex (4,7,9),true,(9957/62500)⟩⟩,
   .regular ⟨.polynomial 26,[452, 5, 422],⟨areaIndex (0,3,4),true,(355473/1000000)⟩⟩, .regular ⟨.polynomial 27,[453, 4, 421],⟨areaIndex (0,3,5),true,(42401/100000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(42401/100000)⟩, ⟨areaIndex (0,3,4),true,(355473/1000000)⟩, ⟨areaIndex (4,7,9),true,(9957/62500)⟩,
   ⟨areaIndex (1,4,8),true,(186617/1000000)⟩, ⟨areaIndex (1,4,7),true,(43057/200000)⟩, ⟨areaIndex (0,5,8),true,(23801/100000)⟩,
   ⟨areaIndex (4,5,7),true,(217261/1000000)⟩, ⟨areaIndex (0,4,8),true,(169473/1000000)⟩, ⟨areaIndex (3,8,9),true,(143641/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(213041/1000000)⟩, ⟨areaIndex (3,5,9),true,(233099/500000)⟩, ⟨areaIndex (3,4,9),true,(164819/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 28,[9, 449, 25],⟨areaIndex (0,3,9),true,(246959/500000)⟩⟩, .regular ⟨.polynomial 29,[20, 450, 3],⟨areaIndex (0,4,9),true,(8607/15625)⟩⟩,
   .regular ⟨.polynomial 33,[391, 5, 426],⟨areaIndex (1,3,4),true,(88217/200000)⟩⟩, .regular ⟨.polynomial 35,[436, 434, 9],⟨areaIndex (2,4,5),true,(403261/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[428, 12, 421],⟨areaIndex (3,4,9),true,(329641/1000000)⟩⟩, .support 42 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [0, 403] ⟨areaIndex (3,7,9),true,(4697/25000)⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[418, 430, 13, 460, 467, 449, 10],⟨areaIndex (1,7,8),true,(122011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[419, 431, 14, 461, 6, 2],⟨areaIndex (3,8,9),true,(71821/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[417, 424, 457, 128, 15, 428, 425],⟨areaIndex (4,7,8),true,(104089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[417, 192, 452, 69, 471, 26, 10],⟨areaIndex (0,4,7),true,(298539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[407, 427, 2, 434, 11, 8],⟨areaIndex (0,4,8),true,(6779/40000)⟩⟩, .regular ⟨.polynomial 47,[53, 1, 444],⟨areaIndex (0,2,4),true,(16177/31250)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(16177/31250)⟩, ⟨areaIndex (0,4,8),true,(6779/40000)⟩, ⟨areaIndex (0,4,7),true,(298539/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(104089/1000000)⟩, ⟨areaIndex (3,8,9),true,(71821/500000)⟩, ⟨areaIndex (1,7,8),true,(122011/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(4697/25000)⟩, ⟨areaIndex (3,4,9),true,(329641/1000000)⟩, ⟨areaIndex (2,4,5),true,(403261/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(88217/200000)⟩, ⟨areaIndex (0,4,9),true,(8607/15625)⟩, ⟨areaIndex (0,3,9),true,(246959/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 0,[466, 1, 436],⟨areaIndex (0,3,4),true,(14219/40000)⟩⟩, .regular ⟨.polynomial 49,[22, 462, 7],⟨areaIndex (0,3,9),true,(493921/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[74, 7, 195],⟨areaIndex (1,2,8),true,(367573/1000000)⟩⟩, .regular ⟨.polynomial 53,[439, 436, 6],⟨areaIndex (3,4,7),true,(290089/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[440, 8, 433],⟨areaIndex (3,4,9),true,(164821/500000)⟩⟩, .regular ⟨.polynomial 5,[480, 1, 4, 460, 423],⟨areaIndex (0,3,7),true,(213043/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[472, 1, 4, 442, 430],⟨areaIndex (3,8,9),true,(143643/1000000)⟩⟩, .regular ⟨.polynomial 21,[19, 227, 441, 7, 473, 15, 421],⟨areaIndex (0,5,8),true,(47603/200000)⟩⟩,
   .regular ⟨.polynomial 60,[17, 451, 4, 44, 463, 16, 369],⟨areaIndex (1,4,7),true,(215287/1000000)⟩⟩, .regular ⟨.polynomial 27,[475, 1, 443],⟨areaIndex (0,3,5),true,(84803/200000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 471, 16],⟨areaIndex (0,3,9),true,(493923/1000000)⟩⟩, .regular ⟨.polynomial 66,[83, 2, 456],⟨areaIndex (1,2,4),true,(446159/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(446159/1000000)⟩, ⟨areaIndex (0,3,9),true,(493923/1000000)⟩, ⟨areaIndex (0,3,5),true,(84803/200000)⟩,
   ⟨areaIndex (1,4,7),true,(215287/1000000)⟩, ⟨areaIndex (0,5,8),true,(47603/200000)⟩, ⟨areaIndex (3,8,9),true,(143643/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(213043/1000000)⟩, ⟨areaIndex (3,4,9),true,(164821/500000)⟩, ⟨areaIndex (3,4,7),true,(290089/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(367573/1000000)⟩, ⟨areaIndex (0,3,9),true,(493921/1000000)⟩, ⟨areaIndex (0,3,4),true,(14219/40000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 36,[448, 5, 441],⟨areaIndex (3,4,9),true,(329643/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(329643/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(84803/200000)⟩, ⟨areaIndex (0,3,9),true,(493923/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(446159/1000000)⟩, ⟨areaIndex (1,2,8),true,(367573/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(199881/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(300119/500000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(329643/1000000)⟩, ⟨areaIndex (3,8,9),true,(143643/1000000)⟩]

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
  have hsub : exported.all (state35.contains) = true := by decide +kernel
  intro e he
  exact hb36 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphhhStage1
