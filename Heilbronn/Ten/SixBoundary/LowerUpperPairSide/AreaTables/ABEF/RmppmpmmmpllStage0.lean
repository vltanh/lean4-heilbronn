module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage AB_EF/rmppmpmmmpLL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmmpllStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(74741/200000)), ((21139/200000),(580603/1000000)), ((406669/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((123079/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((39739/200000),(924619/2000000)), ((212863/1000000),(663741/1000000)), ((50597/125000),(907/1000)), ((411847/1000000),(217339/250000)), ((71/100),(1)), ((119863/1000000),(565487/1000000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) true,
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,8,9) false, Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,7),false,(139058310957/200000000000)⟩, ⟨areaIndex (2,3,5),false,(962179783/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(433157209/500000000)⟩, ⟨areaIndex (1,5,9),false,(190814829693/200000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,8),false,(775904956627/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(846296644443/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(168769121243/200000000000)⟩, ⟨areaIndex (0,1,3),false,(136667535377/200000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(31312391079/100000000000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(29419351133/100000000000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (3,4,7) true false
      [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((1),[]), ((1),[3, 8])] (139058310957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (962179783/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (433157209/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (190814829693/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (775904956627/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (846296644443/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (168769121243/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (136667535377/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (31312391079/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (29419351133/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 3 1 4 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 3 2 4 5 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 4 0 3 5 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 8 2 3 5 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 5 1 3 7 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 3 5 0 1 4 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 4 7 2 3 5 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 8 9 2 3 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,1,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,2,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,4,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,5,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,5,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,5,8,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def terms24 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,1,3) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,1,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,3,5) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,8,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (1,2,4) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,4,8) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (2,4,5) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,5,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (3,4,7) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (3,5,7) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 2 5 0 3 4 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 4 8 0 1 3 5

def clause45 : Clause := [(relation45.index facts true).getD []]

def terms46 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation47 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 0 7 1 3 4 5

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 1 7 2 3 5 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 2 7 0 1 3 5

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 4 8 2 3 5 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (2,3,4,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (0,3,9) 7

def clause53 : Clause := [(relation53.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   clause24_holds S hbox hs,
   clause25_holds S hbox hs,
   clause26_holds S hbox hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   clause46_holds S hs,
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 43, 25],⟨areaIndex (1,4,8),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 1,[7, 44, 23],⟨areaIndex (1,5,8),false,(804171/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 37, 24],⟨areaIndex (2,5,8),false,(38809/50000)⟩⟩, .regular ⟨.polynomial 3,[69, 47, 67, 52, 17],⟨areaIndex (1,2,5),true,(26777/250000)⟩⟩,
   .regular ⟨.polynomial 4,[52, 46, 50, 49, 9],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 5,[50, 43, 48, 45, 4],⟨areaIndex (1,3,7),true,(25833/250000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 30, 51, 40, 9],⟨areaIndex (1,3,9),true,(6693/62500)⟩⟩, .regular ⟨.polynomial 7,[52, 27, 1, 32, 8],⟨areaIndex (1,3,8),true,(13331/125000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 31, 52, 39, 10],⟨areaIndex (1,5,7),true,(12267/125000)⟩⟩, .regular ⟨.polynomial 9,[49, 65, 47, 68, 48, 66, 23],⟨areaIndex (4,7,8),true,(93243/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[43, 67, 41, 69, 42, 68, 23],⟨areaIndex (4,5,7),true,(48003/500000)⟩⟩, .regular ⟨.polynomial 11,[69, 50, 33, 76, 67, 52, 18],⟨areaIndex (0,5,8),true,(109023/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(109023/1000000)⟩, ⟨areaIndex (4,5,7),true,(48003/500000)⟩, ⟨areaIndex (4,7,8),true,(93243/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(12267/125000)⟩, ⟨areaIndex (1,3,8),true,(13331/125000)⟩, ⟨areaIndex (1,3,9),true,(6693/62500)⟩,
   ⟨areaIndex (1,3,7),true,(25833/250000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (1,2,5),true,(26777/250000)⟩,
   ⟨areaIndex (2,5,8),false,(38809/50000)⟩, ⟨areaIndex (1,5,8),false,(804171/1000000)⟩, ⟨areaIndex (1,4,8),false,(141661/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[48, 50, 35, 59, 43, 4, 10],⟨areaIndex (2,3,7),true,(62429/500000)⟩⟩, .regular ⟨.polynomial 13,[33, 9, 51, 49, 5, 44, 10],⟨areaIndex (1,3,7),true,(21753/200000)⟩⟩,
   .regular ⟨.polynomial 14,[79, 36, 53, 72, 76, 41, 20],⟨areaIndex (0,4,8),true,(22949/200000)⟩⟩, .regular ⟨.polynomial 15,[36, 47, 45, 41, 49, 4, 17],⟨areaIndex (4,7,9),true,(117147/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[43, 44, 49, 35, 52, 33, 19],⟨areaIndex (5,8,9),true,(28609/250000)⟩⟩, .regular ⟨.polynomial 17,[80, 74, 3],⟨areaIndex (0,1,3),true,(58953/200000)⟩⟩,
   .regular ⟨.polynomial 18,[78, 75, 5],⟨areaIndex (0,2,3),true,(155429/500000)⟩⟩, .regular ⟨.polynomial 19,[75, 7, 41],⟨areaIndex (0,3,5),true,(295023/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[60, 58, 10],⟨areaIndex (1,4,8),true,(279243/1000000)⟩⟩, .regular ⟨.polynomial 21,[12, 59, 37],⟨areaIndex (1,5,8),true,(35517/125000)⟩⟩,
   .regular ⟨.polynomial 22,[54, 53, 11],⟨areaIndex (2,4,5),true,(141003/500000)⟩⟩, .regular ⟨.polynomial 23,[45, 42, 6],⟨areaIndex (3,5,9),true,(75109/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(75109/250000)⟩, ⟨areaIndex (2,4,5),true,(141003/500000)⟩, ⟨areaIndex (1,5,8),true,(35517/125000)⟩,
   ⟨areaIndex (1,4,8),true,(279243/1000000)⟩, ⟨areaIndex (0,3,5),true,(295023/1000000)⟩, ⟨areaIndex (0,2,3),true,(155429/500000)⟩,
   ⟨areaIndex (0,1,3),true,(58953/200000)⟩, ⟨areaIndex (5,8,9),true,(28609/250000)⟩, ⟨areaIndex (4,7,9),true,(117147/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(22949/200000)⟩, ⟨areaIndex (1,3,7),true,(21753/200000)⟩, ⟨areaIndex (2,3,7),true,(62429/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[6],⟨areaIndex (0,3,4),false,(141047/200000)⟩⟩, .regular ⟨.polynomial 25,[70],⟨areaIndex (0,1,4),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 26,[53],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 27,[54],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (2,3,4),false,(358997/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[41, 61, 83, 89, 79, 57, 46],⟨areaIndex (7,8,9),true,(113439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[41, 59, 82, 90, 85, 7, 48],⟨areaIndex (4,5,7),true,(57827/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, true⟩,[6, 56, 16, 87, 44, 43],⟨areaIndex (0,2,8),false,(91787/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[7, 57, 17, 88, 14, 77],⟨areaIndex (1,3,8),true,(130389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[8, 58, 18, 89, 98, 40],⟨areaIndex (1,4,8),false,(322251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[44, 56, 22, 90, 15, 70],⟨areaIndex (2,3,8),true,(53089/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[44, 19, 86, 89, 101, 83, 81],⟨areaIndex (1,2,7),true,(112653/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(112653/1000000)⟩, ⟨areaIndex (2,3,8),true,(53089/500000)⟩, ⟨areaIndex (1,4,8),false,(322251/500000)⟩,
   ⟨areaIndex (1,3,8),true,(130389/1000000)⟩, ⟨areaIndex (0,2,8),false,(91787/125000)⟩, ⟨areaIndex (4,5,7),true,(57827/500000)⟩,
   ⟨areaIndex (7,8,9),true,(113439/1000000)⟩, ⟨areaIndex (2,3,4),false,(358997/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (0,3,4),false,(141047/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[44, 51, 87, 89, 21, 54, 53],⟨areaIndex (4,7,8),true,(95297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[44, 62, 16, 4, 101, 17, 92],⟨areaIndex (0,5,8),true,(1951/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[44, 60, 16, 5, 44],⟨areaIndex (1,5,8),false,(383391/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[45, 61, 17, 6, 35, 11],⟨areaIndex (2,5,8),false,(138463/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[46, 62, 18, 7, 86, 74, 70],⟨areaIndex (2,8,9),true,(117493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[7, 4, 79, 81, 86, 8],⟨areaIndex (1,3,7),true,(118957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[3, 58, 80, 33, 37, 78, 7],⟨areaIndex (2,3,7),true,(86861/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[4, 59, 81, 34, 89, 73, 2],⟨areaIndex (2,7,9),true,(118693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[48, 59, 81, 35, 23, 62, 61],⟨areaIndex (4,7,8),true,(55577/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[17, 68, 76, 2, 17],⟨areaIndex (3,5,7),false,(320139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[6, 62, 75, 77, 112, 110, 108],⟨areaIndex (0,1,7),true,(23597/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[47, 64, 66, 72, 4, 79, 3],⟨areaIndex (2,7,8),true,(5363/50000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(5363/50000)⟩, ⟨areaIndex (0,1,7),true,(23597/200000)⟩, ⟨areaIndex (3,5,7),false,(320139/500000)⟩,
   ⟨areaIndex (4,7,8),true,(55577/500000)⟩, ⟨areaIndex (2,7,9),true,(118693/1000000)⟩, ⟨areaIndex (2,3,7),true,(86861/500000)⟩,
   ⟨areaIndex (1,3,7),true,(118957/1000000)⟩, ⟨areaIndex (2,8,9),true,(117493/1000000)⟩, ⟨areaIndex (2,5,8),false,(138463/200000)⟩,
   ⟨areaIndex (1,5,8),false,(383391/500000)⟩, ⟨areaIndex (0,5,8),true,(1951/12500)⟩, ⟨areaIndex (4,7,8),true,(95297/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[48, 65, 67, 73, 71, 17, 63],⟨areaIndex (5,7,8),true,(378/3125)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 0, 69, 71, 85, 6],⟨areaIndex (2,3,8),true,(31509/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 1, 70, 72, 84, 80, 6],⟨areaIndex (2,8,9),true,(30937/250000)⟩⟩, .regular ⟨.polynomial 29,[3, 71],⟨areaIndex (2,3,5),true,(70711/100000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 109, 10],⟨areaIndex (0,1,3),true,(164971/500000)⟩⟩, .regular ⟨.polynomial 31,[6, 105, 91],⟨areaIndex (0,1,8),true,(60797/200000)⟩⟩,
   .regular ⟨.polynomial 32,[110, 16, 76],⟨areaIndex (0,3,5),true,(1069/3125)⟩⟩, .regular ⟨.polynomial 33,[107, 106, 25],⟨areaIndex (0,8,9),true,(299439/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[20, 96, 88],⟨areaIndex (1,2,4),true,(298653/1000000)⟩⟩, .regular ⟨.polynomial 35,[97, 95, 12],⟨areaIndex (1,4,8),true,(148577/500000)⟩⟩,
   .regular ⟨.polynomial 2,[30, 8, 80],⟨areaIndex (2,5,8),false,(171991/250000)⟩⟩, .regular ⟨.polynomial 36,[91, 90, 28],⟨areaIndex (2,4,5),true,(150827/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(150827/500000)⟩, ⟨areaIndex (2,5,8),false,(171991/250000)⟩, ⟨areaIndex (1,4,8),true,(148577/500000)⟩,
   ⟨areaIndex (1,2,4),true,(298653/1000000)⟩, ⟨areaIndex (0,8,9),true,(299439/1000000)⟩, ⟨areaIndex (0,3,5),true,(1069/3125)⟩,
   ⟨areaIndex (0,1,8),true,(60797/200000)⟩, ⟨areaIndex (0,1,3),true,(164971/500000)⟩, ⟨areaIndex (2,3,5),true,(70711/100000)⟩,
   ⟨areaIndex (2,8,9),true,(30937/250000)⟩, ⟨areaIndex (2,3,8),true,(31509/250000)⟩, ⟨areaIndex (5,7,8),true,(378/3125)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[91, 16, 75],⟨areaIndex (2,5,9),true,(304693/1000000)⟩⟩, .regular ⟨.polynomial 38,[86, 81, 16],⟨areaIndex (3,4,7),true,(148577/500000)⟩⟩,
   .regular ⟨.polynomial 39,[84, 82, 13],⟨areaIndex (3,5,7),true,(3837/12500)⟩⟩, .regular ⟨.polynomial 40,[129, 118, 127, 124, 37],⟨areaIndex (0,2,5),true,(29419/250000)⟩⟩,
   .regular ⟨.polynomial 41,[130, 105, 128, 7, 38],⟨areaIndex (1,2,5),true,(12289/100000)⟩⟩, .regular ⟨.polynomial 4,[8, 58, 111, 110, 70],⟨areaIndex (1,2,3),true,(26983/250000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 91, 122, 111, 41],⟨areaIndex (1,3,8),true,(33757/250000)⟩⟩, .regular ⟨.polynomial 6,[1, 91, 112, 101, 38],⟨areaIndex (1,3,9),true,(16479/125000)⟩⟩,
   .regular ⟨.polynomial 43,[16, 88, 25, 90, 22],⟨areaIndex (2,3,8),true,(6397/50000)⟩⟩, .regular ⟨.polynomial 8,[4, 6, 113, 100, 41],⟨areaIndex (1,5,7),true,(451/4000)⟩⟩,
   .regular ⟨.polynomial 44,[129, 101, 8, 6, 127, 10, 42],⟨areaIndex (0,4,7),true,(10159/100000)⟩⟩, .regular ⟨.polynomial 13,[91, 6, 109, 19, 4, 102, 12],⟨areaIndex (1,3,7),true,(130453/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(130453/1000000)⟩, ⟨areaIndex (0,4,7),true,(10159/100000)⟩, ⟨areaIndex (1,5,7),true,(451/4000)⟩,
   ⟨areaIndex (2,3,8),true,(6397/50000)⟩, ⟨areaIndex (1,3,9),true,(16479/125000)⟩, ⟨areaIndex (1,3,8),true,(33757/250000)⟩,
   ⟨areaIndex (1,2,3),true,(26983/250000)⟩, ⟨areaIndex (1,2,5),true,(12289/100000)⟩, ⟨areaIndex (0,2,5),true,(29419/250000)⟩,
   ⟨areaIndex (3,5,7),true,(3837/12500)⟩, ⟨areaIndex (3,4,7),true,(148577/500000)⟩, ⟨areaIndex (2,5,9),true,(304693/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 15,[48, 104, 11, 10, 106, 41, 44],⟨areaIndex (4,7,9),true,(17811/125000)⟩⟩, .regular ⟨.polynomial 45,[20, 91, 18, 15, 137, 98, 79],⟨areaIndex (0,4,8),true,(142383/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[101, 23, 14, 93, 22, 91, 45],⟨areaIndex (5,8,9),true,(146691/1000000)⟩⟩, .regular ⟨.polynomial 17,[28, 132, 3],⟨areaIndex (0,1,3),true,(170719/500000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 114, 27],⟨areaIndex (1,5,8),true,(32671/100000)⟩⟩, .regular ⟨.polynomial 23,[99, 96, 2],⟨areaIndex (3,5,9),true,(332691/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (0,3,4),false,(329281/500000)⟩⟩, .support 46 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [25, 45] ⟨areaIndex (0,1,4),true,(11247/100000)⟩,
   .regular ⟨.polynomial 28,[20],⟨areaIndex (2,3,4),false,(349173/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[93, 113, 10, 141, 25, 30, 98],⟨areaIndex (7,8,9),true,(7461/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[50, 34, 134, 142, 137, 22, 100],⟨areaIndex (4,5,7),true,(59713/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, true⟩,[4, 108, 9, 139, 96, 95],⟨areaIndex (0,2,8),false,(45391/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(45391/62500)⟩, ⟨areaIndex (4,5,7),true,(59713/500000)⟩, ⟨areaIndex (7,8,9),true,(7461/62500)⟩,
   ⟨areaIndex (2,3,4),false,(349173/500000)⟩, ⟨areaIndex (0,1,4),true,(11247/100000)⟩, ⟨areaIndex (0,3,4),false,(329281/500000)⟩,
   ⟨areaIndex (3,5,9),true,(332691/1000000)⟩, ⟨areaIndex (1,5,8),true,(32671/100000)⟩, ⟨areaIndex (0,1,3),true,(170719/500000)⟩,
   ⟨areaIndex (5,8,9),true,(146691/1000000)⟩, ⟨areaIndex (0,4,8),true,(142383/1000000)⟩, ⟨areaIndex (4,7,9),true,(17811/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[5, 109, 10, 140, 8, 129],⟨areaIndex (1,3,8),true,(146221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[6, 110, 11, 141, 5, 92],⟨areaIndex (1,4,8),false,(625841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[95, 13, 137, 15, 152, 29, 132],⟨areaIndex (1,2,7),true,(11473/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[94, 25, 127, 15, 151, 32, 142],⟨areaIndex (0,5,7),true,(59451/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[95, 113, 30, 3, 152, 33, 143],⟨areaIndex (0,5,8),true,(87881/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[95, 111, 12, 4, 95],⟨areaIndex (1,5,8),false,(15019/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[96, 112, 13, 5, 25, 62],⟨areaIndex (2,5,8),false,(676331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[97, 113, 14, 6, 137, 125, 30],⟨areaIndex (2,8,9),true,(124261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[2, 43, 130, 22, 26, 40, 23],⟨areaIndex (2,3,7),true,(9257/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[3, 44, 131, 23, 139, 32, 1],⟨areaIndex (2,7,9),true,(12391/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[98, 109, 131, 24, 36, 112, 111],⟨areaIndex (4,7,8),true,(1129/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[67, 32, 126, 2, 67],⟨areaIndex (3,5,7),false,(31443/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(31443/50000)⟩, ⟨areaIndex (4,7,8),true,(1129/10000)⟩, ⟨areaIndex (2,7,9),true,(12391/100000)⟩,
   ⟨areaIndex (2,3,7),true,(9257/50000)⟩, ⟨areaIndex (2,8,9),true,(124261/1000000)⟩, ⟨areaIndex (2,5,8),false,(676331/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(15019/20000)⟩, ⟨areaIndex (0,5,8),true,(87881/500000)⟩, ⟨areaIndex (0,5,7),true,(59451/500000)⟩,
   ⟨areaIndex (1,2,7),true,(11473/100000)⟩, ⟨areaIndex (1,4,8),false,(625841/1000000)⟩, ⟨areaIndex (1,3,8),true,(146221/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[5, 47, 48, 127, 162, 160, 42],⟨areaIndex (0,1,7),true,(122011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[97, 114, 116, 122, 4, 129, 3],⟨areaIndex (2,7,8),true,(109489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[98, 115, 117, 123, 35, 15, 113],⟨areaIndex (5,7,8),true,(125213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 0, 119, 121, 133, 38, 5],⟨areaIndex (2,8,9),true,(128877/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[2, 120],⟨areaIndex (2,3,5),true,(709339/1000000)⟩⟩, .regular ⟨.polynomial 30,[4, 158, 29],⟨areaIndex (0,1,3),true,(43183/125000)⟩⟩,
   .regular ⟨.polynomial 31,[5, 154, 140],⟨areaIndex (0,1,8),true,(308011/1000000)⟩⟩, .regular ⟨.polynomial 32,[159, 14, 125],⟨areaIndex (0,3,5),true,(180881/500000)⟩⟩,
   .regular ⟨.polynomial 33,[156, 155, 22],⟨areaIndex (0,8,9),true,(9543/31250)⟩⟩, .regular ⟨.polynomial 34,[18, 145, 137],⟨areaIndex (1,2,4),true,(30073/100000)⟩⟩,
   .regular ⟨.polynomial 35,[146, 144, 11],⟨areaIndex (1,4,8),true,(2989/10000)⟩⟩, .regular ⟨.polynomial 36,[139, 138, 24],⟨areaIndex (2,4,5),true,(152713/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(152713/500000)⟩, ⟨areaIndex (1,4,8),true,(2989/10000)⟩, ⟨areaIndex (1,2,4),true,(30073/100000)⟩,
   ⟨areaIndex (0,8,9),true,(9543/31250)⟩, ⟨areaIndex (0,3,5),true,(180881/500000)⟩, ⟨areaIndex (0,1,8),true,(308011/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(43183/125000)⟩, ⟨areaIndex (2,3,5),true,(709339/1000000)⟩, ⟨areaIndex (2,8,9),true,(128877/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(125213/1000000)⟩, ⟨areaIndex (2,7,8),true,(109489/1000000)⟩, ⟨areaIndex (0,1,7),true,(122011/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 37,[139, 14, 123],⟨areaIndex (2,5,9),true,(30991/100000)⟩⟩, .regular ⟨.polynomial 38,[134, 129, 14],⟨areaIndex (3,4,7),true,(2989/10000)⟩⟩,
   .regular ⟨.polynomial 39,[132, 130, 11],⟨areaIndex (3,5,7),true,(311213/1000000)⟩⟩, .regular ⟨.polynomial 41,[177, 152, 175, 5, 85],⟨areaIndex (1,2,5),true,(123521/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 44, 158, 157, 117],⟨areaIndex (1,2,3),true,(116501/1000000)⟩⟩, .regular ⟨.polynomial 42,[11, 138, 169, 158, 34],⟨areaIndex (1,3,8),true,(146789/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 138, 159, 148, 33],⟨areaIndex (1,3,9),true,(27793/200000)⟩⟩, .regular ⟨.polynomial 43,[14, 135, 22, 137, 19],⟨areaIndex (2,3,8),true,(132281/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[36, 143, 171, 161, 37],⟨areaIndex (1,4,5),true,(113887/1000000)⟩⟩, .regular ⟨.polynomial 8,[5, 6, 161, 148, 89],⟨areaIndex (1,5,7),true,(56771/500000)⟩⟩,
   .regular ⟨.polynomial 48,[163, 30, 145, 21, 1, 175, 124],⟨areaIndex (0,4,7),true,(105493/1000000)⟩⟩, .regular ⟨.polynomial 49,[41, 32, 10, 47, 153, 1, 91],⟨areaIndex (1,7,9),true,(98299/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(98299/1000000)⟩, ⟨areaIndex (0,4,7),true,(105493/1000000)⟩, ⟨areaIndex (1,5,7),true,(56771/500000)⟩,
   ⟨areaIndex (1,4,5),true,(113887/1000000)⟩, ⟨areaIndex (2,3,8),true,(132281/1000000)⟩, ⟨areaIndex (1,3,9),true,(27793/200000)⟩,
   ⟨areaIndex (1,3,8),true,(146789/1000000)⟩, ⟨areaIndex (1,2,3),true,(116501/1000000)⟩, ⟨areaIndex (1,2,5),true,(123521/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(311213/1000000)⟩, ⟨areaIndex (3,4,7),true,(2989/10000)⟩, ⟨areaIndex (2,5,9),true,(30991/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 13,[140, 8, 158, 19, 6, 151, 29],⟨areaIndex (1,3,7),true,(33677/250000)⟩⟩, .regular ⟨.polynomial 15,[43, 153, 12, 11, 155, 38, 93],⟨areaIndex (4,7,9),true,(18561/125000)⟩⟩,
   .regular ⟨.polynomial 45,[20, 140, 18, 15, 186, 147, 128],⟨areaIndex (0,4,8),true,(75193/500000)⟩⟩, .regular ⟨.polynomial 16,[150, 23, 15, 142, 22, 140, 42],⟨areaIndex (5,8,9),true,(1523/10000)⟩⟩,
   .regular ⟨.polynomial 17,[27, 181, 3],⟨areaIndex (0,1,3),true,(349719/1000000)⟩⟩, .regular ⟨.polynomial 21,[7, 163, 26],⟨areaIndex (1,5,8),true,(66351/200000)⟩⟩,
   .regular ⟨.polynomial 23,[148, 145, 2],⟨areaIndex (3,5,9),true,(3383/10000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (0,3,4),false,(650281/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[48],⟨areaIndex (1,3,4),false,(88753/100000)⟩⟩, .support 46 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [26, 43] ⟨areaIndex (0,1,4),true,(119579/1000000)⟩,
   .regular ⟨.polynomial 28,[22],⟨areaIndex (2,3,4),false,(347287/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[143, 163, 12, 191, 26, 31, 148],⟨areaIndex (7,8,9),true,(12081/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(12081/100000)⟩, ⟨areaIndex (2,3,4),false,(347287/500000)⟩, ⟨areaIndex (0,1,4),true,(119579/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(88753/100000)⟩, ⟨areaIndex (0,3,4),false,(650281/1000000)⟩, ⟨areaIndex (3,5,9),true,(3383/10000)⟩,
   ⟨areaIndex (1,5,8),true,(66351/200000)⟩, ⟨areaIndex (0,1,3),true,(349719/1000000)⟩, ⟨areaIndex (5,8,9),true,(1523/10000)⟩,
   ⟨areaIndex (0,4,8),true,(75193/500000)⟩, ⟨areaIndex (4,7,9),true,(18561/125000)⟩, ⟨areaIndex (1,3,7),true,(33677/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[48, 34, 184, 192, 187, 24, 150],⟨areaIndex (4,5,7),true,(60101/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, true⟩,[5, 158, 10, 189, 146, 145],⟨areaIndex (0,2,8),false,(724697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[6, 159, 11, 190, 9, 179],⟨areaIndex (1,3,8),true,(149267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[7, 160, 12, 191, 5, 6],⟨areaIndex (1,4,8),false,(616569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[145, 14, 187, 17, 202, 30, 182],⟨areaIndex (1,2,7),true,(114949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[8, 27, 177, 16, 201, 33, 192],⟨areaIndex (0,5,7),true,(60581/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[9, 163, 31, 3, 202, 34, 193],⟨areaIndex (0,5,8),true,(22939/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[145, 161, 13, 4, 145],⟨areaIndex (1,5,8),false,(11686/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[146, 162, 14, 5, 28, 112],⟨areaIndex (2,5,8),false,(673481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[1, 42, 179, 23, 28, 40, 25],⟨areaIndex (2,3,7),true,(96307/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[2, 43, 180, 24, 188, 33, 42],⟨areaIndex (2,7,9),true,(62709/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[147, 158, 23, 25, 36, 161, 160],⟨areaIndex (4,7,8),true,(11307/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(11307/100000)⟩, ⟨areaIndex (2,7,9),true,(62709/500000)⟩, ⟨areaIndex (2,3,7),true,(96307/500000)⟩,
   ⟨areaIndex (2,5,8),false,(673481/1000000)⟩, ⟨areaIndex (1,5,8),false,(11686/15625)⟩, ⟨areaIndex (0,5,8),true,(22939/125000)⟩,
   ⟨areaIndex (0,5,7),true,(60581/500000)⟩, ⟨areaIndex (1,2,7),true,(114949/1000000)⟩, ⟨areaIndex (1,4,8),false,(616569/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(149267/1000000)⟩, ⟨areaIndex (0,2,8),false,(724697/1000000)⟩, ⟨areaIndex (4,5,7),true,(60101/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[116, 33, 175, 2, 116],⟨areaIndex (3,5,7),false,(310693/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[4, 46, 47, 176, 211, 209, 42],⟨areaIndex (0,1,7),true,(12269/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[146, 163, 165, 171, 4, 178, 3],⟨areaIndex (2,7,8),true,(110693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[147, 164, 166, 172, 36, 14, 162],⟨areaIndex (5,7,8),true,(125887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 0, 168, 170, 182, 39, 5],⟨areaIndex (2,8,9),true,(26063/200000)⟩⟩, .regular ⟨.polynomial 29,[2, 169],⟨areaIndex (2,3,5),true,(710543/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 207, 29],⟨areaIndex (0,1,3),true,(175199/500000)⟩⟩, .regular ⟨.polynomial 31,[5, 203, 189],⟨areaIndex (0,1,8),true,(30869/100000)⟩⟩,
   .regular ⟨.polynomial 32,[208, 13, 174],⟨areaIndex (0,3,5),true,(46189/125000)⟩⟩, .regular ⟨.polynomial 33,[205, 204, 21],⟨areaIndex (0,8,9),true,(30681/100000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 194, 186],⟨areaIndex (1,2,4),true,(300949/1000000)⟩⟩, .regular ⟨.polynomial 35,[195, 193, 11],⟨areaIndex (1,4,8),true,(29907/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(29907/100000)⟩, ⟨areaIndex (1,2,4),true,(300949/1000000)⟩, ⟨areaIndex (0,8,9),true,(30681/100000)⟩,
   ⟨areaIndex (0,3,5),true,(46189/125000)⟩, ⟨areaIndex (0,1,8),true,(30869/100000)⟩, ⟨areaIndex (0,1,3),true,(175199/500000)⟩,
   ⟨areaIndex (2,3,5),true,(710543/1000000)⟩, ⟨areaIndex (2,8,9),true,(26063/200000)⟩, ⟨areaIndex (5,7,8),true,(125887/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(110693/1000000)⟩, ⟨areaIndex (0,1,7),true,(12269/100000)⟩, ⟨areaIndex (3,5,7),false,(310693/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 36,[188, 187, 23],⟨areaIndex (2,4,5),true,(153101/500000)⟩⟩, .regular ⟨.polynomial 37,[188, 14, 172],⟨areaIndex (2,5,9),true,(155709/500000)⟩⟩,
   .regular ⟨.polynomial 38,[183, 178, 14],⟨areaIndex (3,4,7),true,(29907/100000)⟩⟩, .regular ⟨.polynomial 39,[181, 179, 11],⟨areaIndex (3,5,7),true,(311887/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[226, 43, 224, 5, 134],⟨areaIndex (1,2,5),true,(126077/1000000)⟩⟩, .regular ⟨.polynomial 4,[6, 46, 207, 206, 166],⟨areaIndex (1,2,3),true,(59467/500000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 187, 218, 207, 34],⟨areaIndex (1,3,8),true,(37341/250000)⟩⟩, .regular ⟨.polynomial 6,[1, 187, 208, 197, 32],⟨areaIndex (1,3,9),true,(140697/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 184, 22, 186, 19],⟨areaIndex (2,3,8),true,(135171/1000000)⟩⟩, .regular ⟨.polynomial 47,[35, 192, 220, 210, 37],⟨areaIndex (1,4,5),true,(58177/500000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 6, 210, 197, 138],⟨areaIndex (1,5,7),true,(114513/1000000)⟩⟩, .regular ⟨.polynomial 48,[212, 29, 194, 21, 1, 224, 173],⟨areaIndex (0,4,7),true,(26843/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(26843/250000)⟩, ⟨areaIndex (1,5,7),true,(114513/1000000)⟩, ⟨areaIndex (1,4,5),true,(58177/500000)⟩,
   ⟨areaIndex (2,3,8),true,(135171/1000000)⟩, ⟨areaIndex (1,3,9),true,(140697/1000000)⟩, ⟨areaIndex (1,3,8),true,(37341/250000)⟩,
   ⟨areaIndex (1,2,3),true,(59467/500000)⟩, ⟨areaIndex (1,2,5),true,(126077/1000000)⟩, ⟨areaIndex (3,5,7),true,(311887/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(29907/100000)⟩, ⟨areaIndex (2,5,9),true,(155709/500000)⟩, ⟨areaIndex (2,4,5),true,(153101/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 49,[41, 31, 10, 47, 202, 1, 140],⟨areaIndex (1,7,9),true,(25217/250000)⟩⟩, .regular ⟨.polynomial 13,[189, 8, 207, 19, 6, 200, 28],⟨areaIndex (1,3,7),true,(136153/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[19, 201, 17, 33, 234, 28, 176],⟨areaIndex (0,2,7),true,(46949/500000)⟩⟩, .regular ⟨.polynomial 15,[44, 203, 13, 12, 205, 38, 143],⟨areaIndex (4,7,9),true,(74849/500000)⟩⟩,
   .regular ⟨.polynomial 45,[21, 190, 19, 16, 236, 197, 178],⟨areaIndex (0,4,8),true,(38313/250000)⟩⟩, .regular ⟨.polynomial 16,[200, 24, 16, 192, 23, 190, 42],⟨areaIndex (5,8,9),true,(30717/200000)⟩⟩,
   .regular ⟨.polynomial 17,[28, 231, 4],⟨areaIndex (0,1,3),true,(351843/1000000)⟩⟩, .regular ⟨.polynomial 21,[8, 213, 27],⟨areaIndex (1,5,8),true,(1667/5000)⟩⟩,
   .regular ⟨.polynomial 23,[198, 195, 2],⟨areaIndex (3,5,9),true,(67917/200000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (0,3,4),false,(648157/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[48],⟨areaIndex (1,3,4),false,(880421/1000000)⟩⟩, .support 46 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [27, 43] ⟨areaIndex (0,1,4),true,(1533/12500)⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(1533/12500)⟩, ⟨areaIndex (1,3,4),false,(880421/1000000)⟩, ⟨areaIndex (0,3,4),false,(648157/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(67917/200000)⟩, ⟨areaIndex (1,5,8),true,(1667/5000)⟩, ⟨areaIndex (0,1,3),true,(351843/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(30717/200000)⟩, ⟨areaIndex (0,4,8),true,(38313/250000)⟩, ⟨areaIndex (4,7,9),true,(74849/500000)⟩,
   ⟨areaIndex (0,2,7),true,(46949/500000)⟩, ⟨areaIndex (1,3,7),true,(136153/1000000)⟩, ⟨areaIndex (1,7,9),true,(25217/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 28,[23],⟨areaIndex (2,3,4),false,(346899/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[193, 213, 13, 10, 27, 32, 198],⟨areaIndex (7,8,9),true,(121229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[48, 35, 234, 11, 237, 25, 200],⟨areaIndex (4,5,7),true,(3009/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, true⟩,[5, 208, 10, 239, 196, 195],⟨areaIndex (0,2,8),false,(11317/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[6, 209, 11, 240, 9, 229],⟨areaIndex (1,3,8),true,(150061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[7, 210, 12, 241, 5, 6],⟨areaIndex (1,4,8),false,(152543/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[195, 14, 237, 18, 252, 31, 232],⟨areaIndex (1,2,7),true,(114973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[8, 28, 227, 17, 251, 34, 242],⟨areaIndex (0,5,7),true,(3819/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[9, 213, 32, 3, 252, 35, 243],⟨areaIndex (0,5,8),true,(11683/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[195, 211, 13, 4, 195],⟨areaIndex (1,5,8),false,(74711/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[196, 212, 14, 5, 29, 162],⟨areaIndex (2,5,8),false,(336257/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[1, 43, 229, 24, 29, 41, 26],⟨areaIndex (2,3,7),true,(97533/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(97533/500000)⟩, ⟨areaIndex (2,5,8),false,(336257/500000)⟩, ⟨areaIndex (1,5,8),false,(74711/100000)⟩,
   ⟨areaIndex (0,5,8),true,(11683/62500)⟩, ⟨areaIndex (0,5,7),true,(3819/31250)⟩, ⟨areaIndex (1,2,7),true,(114973/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(152543/250000)⟩, ⟨areaIndex (1,3,8),true,(150061/1000000)⟩, ⟨areaIndex (0,2,8),false,(11317/15625)⟩,
   ⟨areaIndex (4,5,7),true,(3009/25000)⟩, ⟨areaIndex (7,8,9),true,(121229/1000000)⟩, ⟨areaIndex (2,3,4),false,(346899/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[2, 44, 230, 25, 238, 34, 43],⟨areaIndex (2,7,9),true,(31477/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[197, 208, 24, 26, 37, 211, 210],⟨areaIndex (4,7,8),true,(113087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[166, 34, 225, 2, 166],⟨areaIndex (3,5,7),false,(309467/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[4, 47, 48, 226, 261, 259, 43],⟨areaIndex (0,1,7),true,(122827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[196, 213, 215, 221, 4, 228, 3],⟨areaIndex (2,7,8),true,(111087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[197, 214, 216, 222, 37, 14, 212],⟨areaIndex (5,7,8),true,(62999/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 0, 218, 220, 232, 40, 5],⟨areaIndex (2,8,9),true,(130763/1000000)⟩⟩, .regular ⟨.polynomial 29,[2, 219],⟨areaIndex (2,3,5),true,(710937/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 257, 30],⟨areaIndex (0,1,3),true,(17599/50000)⟩⟩, .regular ⟨.polynomial 31,[5, 253, 239],⟨areaIndex (0,1,8),true,(308827/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[258, 13, 224],⟨areaIndex (0,3,5),true,(5827/15625)⟩⟩, .regular ⟨.polynomial 33,[255, 254, 21],⟨areaIndex (0,8,9),true,(307229/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(307229/1000000)⟩, ⟨areaIndex (0,3,5),true,(5827/15625)⟩, ⟨areaIndex (0,1,8),true,(308827/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(17599/50000)⟩, ⟨areaIndex (2,3,5),true,(710937/1000000)⟩, ⟨areaIndex (2,8,9),true,(130763/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(62999/500000)⟩, ⟨areaIndex (2,7,8),true,(111087/1000000)⟩, ⟨areaIndex (0,1,7),true,(122827/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(309467/500000)⟩, ⟨areaIndex (4,7,8),true,(113087/1000000)⟩, ⟨areaIndex (2,7,9),true,(31477/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 34,[17, 244, 236],⟨areaIndex (1,2,4),true,(300973/1000000)⟩⟩, .regular ⟨.polynomial 35,[245, 243, 11],⟨areaIndex (1,4,8),true,(299087/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[238, 237, 23],⟨areaIndex (2,4,5),true,(7659/25000)⟩⟩, .regular ⟨.polynomial 37,[238, 14, 222],⟨areaIndex (2,5,9),true,(77977/250000)⟩⟩,
   .regular ⟨.polynomial 38,[233, 228, 14],⟨areaIndex (3,4,7),true,(299087/1000000)⟩⟩, .regular ⟨.polynomial 39,[231, 229, 11],⟨areaIndex (3,5,7),true,(155999/500000)⟩⟩,
   .regular ⟨.polynomial 41,[276, 44, 274, 5, 184],⟨areaIndex (1,2,5),true,(63417/500000)⟩⟩, .regular ⟨.polynomial 4,[6, 47, 257, 256, 216],⟨areaIndex (1,2,3),true,(747/6250)⟩⟩,
   .regular ⟨.polynomial 42,[11, 237, 268, 257, 34],⟨areaIndex (1,3,8),true,(150081/1000000)⟩⟩, .regular ⟨.polynomial 6,[1, 237, 258, 247, 32],⟨areaIndex (1,3,9),true,(14109/100000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 234, 22, 236, 19],⟨areaIndex (2,3,8),true,(68067/500000)⟩⟩, .regular ⟨.polynomial 47,[35, 242, 270, 260, 37],⟨areaIndex (1,4,5),true,(58587/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(58587/500000)⟩, ⟨areaIndex (2,3,8),true,(68067/500000)⟩, ⟨areaIndex (1,3,9),true,(14109/100000)⟩,
   ⟨areaIndex (1,3,8),true,(150081/1000000)⟩, ⟨areaIndex (1,2,3),true,(747/6250)⟩, ⟨areaIndex (1,2,5),true,(63417/500000)⟩,
   ⟨areaIndex (3,5,7),true,(155999/500000)⟩, ⟨areaIndex (3,4,7),true,(299087/1000000)⟩, ⟨areaIndex (2,5,9),true,(77977/250000)⟩,
   ⟨areaIndex (2,4,5),true,(7659/25000)⟩, ⟨areaIndex (1,4,8),true,(299087/1000000)⟩, ⟨areaIndex (1,2,4),true,(300973/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 8,[5, 6, 260, 247, 188],⟨areaIndex (1,5,7),true,(114789/1000000)⟩⟩, .regular ⟨.polynomial 48,[262, 29, 244, 21, 1, 274, 223],⟨areaIndex (0,4,7),true,(21639/200000)⟩⟩,
   .regular ⟨.polynomial 49,[41, 31, 10, 48, 252, 1, 190],⟨areaIndex (1,7,9),true,(50819/500000)⟩⟩, .regular ⟨.polynomial 13,[239, 8, 257, 19, 6, 250, 28],⟨areaIndex (1,3,7),true,(136607/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[19, 251, 17, 33, 284, 28, 226],⟨areaIndex (0,2,7),true,(47341/500000)⟩⟩, .regular ⟨.polynomial 15,[44, 253, 13, 12, 255, 38, 193],⟨areaIndex (4,7,9),true,(150013/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[21, 240, 19, 16, 286, 247, 228],⟨areaIndex (0,4,8),true,(154439/1000000)⟩⟩, .regular ⟨.polynomial 17,[27, 280, 3],⟨areaIndex (0,1,3),true,(176217/500000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 262, 26],⟨areaIndex (1,5,8),true,(333787/1000000)⟩⟩, .regular ⟨.polynomial 24,[1],⟨areaIndex (0,3,4),false,(323783/500000)⟩⟩,
   .regular ⟨.polynomial 25,[46],⟨areaIndex (1,3,4),false,(10967/12500)⟩⟩, .support 46 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [25, 41] ⟨areaIndex (0,1,4),true,(62313/500000)⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(62313/500000)⟩, ⟨areaIndex (1,3,4),false,(10967/12500)⟩, ⟨areaIndex (0,3,4),false,(323783/500000)⟩,
   ⟨areaIndex (1,5,8),true,(333787/1000000)⟩, ⟨areaIndex (0,1,3),true,(176217/500000)⟩, ⟨areaIndex (0,4,8),true,(154439/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(150013/1000000)⟩, ⟨areaIndex (0,2,7),true,(47341/500000)⟩, ⟨areaIndex (1,3,7),true,(136607/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(50819/500000)⟩, ⟨areaIndex (0,4,7),true,(21639/200000)⟩, ⟨areaIndex (1,5,7),true,(114789/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 28,[21],⟨areaIndex (2,3,4),false,(17341/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[241, 261, 11, 8, 25, 30, 246],⟨areaIndex (7,8,9),true,(121369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[46, 33, 282, 9, 285, 23, 248],⟨areaIndex (4,5,7),true,(24079/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, true⟩,[5, 256, 8, 287, 244, 243],⟨areaIndex (0,2,8),false,(181043/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[6, 257, 9, 288, 8, 277],⟨areaIndex (1,3,8),true,(150283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[7, 258, 10, 289, 5, 6],⟨areaIndex (1,4,8),false,(607459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[243, 12, 285, 16, 300, 29, 280],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[8, 26, 275, 15, 299, 32, 290],⟨areaIndex (0,5,7),true,(7667/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[9, 261, 30, 3, 300, 33, 291],⟨areaIndex (0,5,8),true,(7537/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[243, 259, 12, 4, 243],⟨areaIndex (1,5,8),false,(93361/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[244, 260, 13, 5, 27, 210],⟨areaIndex (2,5,8),false,(8403/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[1, 41, 277, 22, 27, 39, 24],⟨areaIndex (2,3,7),true,(97857/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(97857/500000)⟩, ⟨areaIndex (2,5,8),false,(8403/12500)⟩, ⟨areaIndex (1,5,8),false,(93361/125000)⟩,
   ⟨areaIndex (0,5,8),true,(7537/40000)⟩, ⟨areaIndex (0,5,7),true,(7667/62500)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩,
   ⟨areaIndex (1,4,8),false,(607459/1000000)⟩, ⟨areaIndex (1,3,8),true,(150283/1000000)⟩, ⟨areaIndex (0,2,8),false,(181043/250000)⟩,
   ⟨areaIndex (4,5,7),true,(24079/200000)⟩, ⟨areaIndex (7,8,9),true,(121369/1000000)⟩, ⟨areaIndex (2,3,4),false,(17341/25000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[2, 42, 278, 23, 286, 32, 41],⟨areaIndex (2,7,9),true,(126061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[245, 256, 22, 24, 35, 259, 258],⟨areaIndex (4,7,8),true,(1767/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[214, 32, 273, 2, 214],⟨areaIndex (3,5,7),false,(309143/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[4, 45, 46, 274, 309, 307, 41],⟨areaIndex (0,1,7),true,(61429/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[244, 261, 263, 269, 4, 276, 3],⟨areaIndex (2,7,8),true,(55597/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[245, 262, 264, 270, 35, 14, 260],⟨areaIndex (5,7,8),true,(63009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 0, 266, 268, 280, 38, 5],⟨areaIndex (2,8,9),true,(1309/10000)⟩⟩, .regular ⟨.polynomial 29,[2, 267],⟨areaIndex (2,3,5),true,(177761/250000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 305, 28],⟨areaIndex (0,1,3),true,(70493/200000)⟩⟩, .regular ⟨.polynomial 31,[5, 301, 287],⟨areaIndex (0,1,8),true,(154429/500000)⟩⟩,
   .regular ⟨.polynomial 32,[306, 13, 272],⟨areaIndex (0,3,5),true,(14977/40000)⟩⟩, .regular ⟨.polynomial 33,[303, 302, 21],⟨areaIndex (0,8,9),true,(307369/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(307369/1000000)⟩, ⟨areaIndex (0,3,5),true,(14977/40000)⟩, ⟨areaIndex (0,1,8),true,(154429/500000)⟩,
   ⟨areaIndex (0,1,3),true,(70493/200000)⟩, ⟨areaIndex (2,3,5),true,(177761/250000)⟩, ⟨areaIndex (2,8,9),true,(1309/10000)⟩,
   ⟨areaIndex (5,7,8),true,(63009/500000)⟩, ⟨areaIndex (2,7,8),true,(55597/500000)⟩, ⟨areaIndex (0,1,7),true,(61429/500000)⟩,
   ⟨areaIndex (3,5,7),false,(309143/500000)⟩, ⟨areaIndex (4,7,8),true,(1767/15625)⟩, ⟨areaIndex (2,7,9),true,(126061/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 34,[17, 292, 284],⟨areaIndex (1,2,4),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 35,[293, 291, 11],⟨areaIndex (1,4,8),true,(18693/62500)⟩⟩,
   .regular ⟨.polynomial 36,[286, 285, 23],⟨areaIndex (2,4,5),true,(61279/200000)⟩⟩, .regular ⟨.polynomial 37,[286, 14, 270],⟨areaIndex (2,5,9),true,(312061/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[281, 276, 14],⟨areaIndex (3,4,7),true,(18693/62500)⟩⟩, .regular ⟨.polynomial 39,[279, 277, 11],⟨areaIndex (3,5,7),true,(156009/500000)⟩⟩,
   .regular ⟨.polynomial 41,[324, 42, 322, 5, 232],⟨areaIndex (1,2,5),true,(31771/250000)⟩⟩, .regular ⟨.polynomial 4,[6, 45, 305, 304, 264],⟨areaIndex (1,2,3),true,(119653/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 285, 316, 305, 34],⟨areaIndex (1,3,8),true,(150287/1000000)⟩⟩, .regular ⟨.polynomial 6,[1, 285, 306, 295, 32],⟨areaIndex (1,3,9),true,(5647/40000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 282, 22, 284, 19],⟨areaIndex (2,3,8),true,(13639/100000)⟩⟩, .regular ⟨.polynomial 47,[35, 290, 318, 308, 37],⟨areaIndex (1,4,5),true,(58783/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(58783/500000)⟩, ⟨areaIndex (2,3,8),true,(13639/100000)⟩, ⟨areaIndex (1,3,9),true,(5647/40000)⟩,
   ⟨areaIndex (1,3,8),true,(150287/1000000)⟩, ⟨areaIndex (1,2,3),true,(119653/1000000)⟩, ⟨areaIndex (1,2,5),true,(31771/250000)⟩,
   ⟨areaIndex (3,5,7),true,(156009/500000)⟩, ⟨areaIndex (3,4,7),true,(18693/62500)⟩, ⟨areaIndex (2,5,9),true,(312061/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(61279/200000)⟩, ⟨areaIndex (1,4,8),true,(18693/62500)⟩, ⟨areaIndex (1,2,4),true,(12039/40000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 8,[5, 6, 308, 295, 236],⟨areaIndex (1,5,7),true,(57439/500000)⟩⟩, .regular ⟨.polynomial 48,[310, 29, 292, 21, 1, 322, 271],⟨areaIndex (0,4,7),true,(1357/12500)⟩⟩,
   .regular ⟨.polynomial 13,[286, 7, 304, 18, 5, 297, 27],⟨areaIndex (1,3,7),true,(6837/50000)⟩⟩, .regular ⟨.polynomial 50,[18, 298, 16, 32, 331, 27, 273],⟨areaIndex (0,2,7),true,(94963/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[19, 286, 17, 14, 332, 293, 274],⟨areaIndex (0,4,8),true,(154937/1000000)⟩⟩, .regular ⟨.polynomial 17,[25, 326, 2],⟨areaIndex (0,1,3),true,(176299/500000)⟩⟩,
   .regular ⟨.polynomial 21,[5, 308, 24],⟨areaIndex (1,5,8),true,(41737/125000)⟩⟩, .regular ⟨.polynomial 24,[1],⟨areaIndex (0,3,4),false,(323701/500000)⟩⟩,
   .regular ⟨.polynomial 25,[44],⟨areaIndex (1,3,4),false,(437687/500000)⟩⟩, .support 46 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [23, 39] ⟨areaIndex (0,1,4),true,(125457/1000000)⟩,
   .regular ⟨.polynomial 28,[19],⟨areaIndex (2,3,4),false,(138721/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[287, 307, 9, 7, 23, 28, 292],⟨areaIndex (7,8,9),true,(60709/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(60709/500000)⟩, ⟨areaIndex (2,3,4),false,(138721/200000)⟩, ⟨areaIndex (0,1,4),true,(125457/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(437687/500000)⟩, ⟨areaIndex (0,3,4),false,(323701/500000)⟩, ⟨areaIndex (1,5,8),true,(41737/125000)⟩,
   ⟨areaIndex (0,1,3),true,(176299/500000)⟩, ⟨areaIndex (0,4,8),true,(154937/1000000)⟩, ⟨areaIndex (0,2,7),true,(94963/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(6837/50000)⟩, ⟨areaIndex (0,4,7),true,(1357/12500)⟩, ⟨areaIndex (1,5,7),true,(57439/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[44, 31, 328, 8, 331, 21, 294],⟨areaIndex (4,5,7),true,(30101/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, true⟩,[5, 302, 8, 333, 290, 289],⟨areaIndex (0,2,8),false,(724139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[6, 303, 9, 334, 8, 323],⟨areaIndex (1,3,8),true,(18793/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[7, 304, 10, 335, 5, 6],⟨areaIndex (1,4,8),false,(18933/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[7, 23, 320, 13, 344, 29, 335],⟨areaIndex (0,5,7),true,(61449/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[8, 306, 27, 2, 345, 30, 336],⟨areaIndex (0,5,8),true,(94577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[288, 304, 11, 3, 288],⟨areaIndex (1,5,8),false,(746827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[289, 305, 12, 4, 24, 255],⟨areaIndex (2,5,8),false,(4201/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[1, 38, 322, 19, 24, 36, 21],⟨areaIndex (2,3,7),true,(195871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[2, 39, 323, 20, 331, 29, 38],⟨areaIndex (2,7,9),true,(31527/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[258, 28, 317, 1, 258],⟨areaIndex (3,5,7),false,(618129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[3, 41, 42, 318, 353, 351, 37],⟨areaIndex (0,1,7),true,(61433/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(61433/500000)⟩, ⟨areaIndex (3,5,7),false,(618129/1000000)⟩, ⟨areaIndex (2,7,9),true,(31527/250000)⟩,
   ⟨areaIndex (2,3,7),true,(195871/1000000)⟩, ⟨areaIndex (2,5,8),false,(4201/6250)⟩, ⟨areaIndex (1,5,8),false,(746827/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(94577/500000)⟩, ⟨areaIndex (0,5,7),true,(61449/500000)⟩, ⟨areaIndex (1,4,8),false,(18933/31250)⟩,
   ⟨areaIndex (1,3,8),true,(18793/125000)⟩, ⟨areaIndex (0,2,8),false,(724139/1000000)⟩, ⟨areaIndex (4,5,7),true,(30101/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[288, 305, 307, 313, 3, 320, 2],⟨areaIndex (2,7,8),true,(111221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[289, 306, 308, 314, 31, 12, 304],⟨areaIndex (5,7,8),true,(126021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 0, 310, 312, 324, 34, 4],⟨areaIndex (2,8,9),true,(130939/1000000)⟩⟩, .regular ⟨.polynomial 29,[2, 311],⟨areaIndex (2,3,5),true,(711071/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 349, 25],⟨areaIndex (0,1,3),true,(176303/500000)⟩⟩, .regular ⟨.polynomial 31,[5, 345, 331],⟨areaIndex (0,1,8),true,(154433/500000)⟩⟩,
   .regular ⟨.polynomial 32,[350, 12, 316],⟨areaIndex (0,3,5),true,(187577/500000)⟩⟩, .regular ⟨.polynomial 33,[347, 346, 19],⟨areaIndex (0,8,9),true,(153709/500000)⟩⟩,
   .regular ⟨.polynomial 36,[328, 327, 19],⟨areaIndex (2,4,5),true,(76601/250000)⟩⟩, .regular ⟨.polynomial 37,[328, 11, 312],⟨areaIndex (2,5,9),true,(78027/250000)⟩⟩,
   .regular ⟨.polynomial 39,[320, 318, 8],⟨areaIndex (3,5,7),true,(312021/1000000)⟩⟩, .regular ⟨.polynomial 41,[365, 35, 363, 46, 273],⟨areaIndex (1,2,5),true,(127203/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(127203/1000000)⟩, ⟨areaIndex (3,5,7),true,(312021/1000000)⟩, ⟨areaIndex (2,5,9),true,(78027/250000)⟩,
   ⟨areaIndex (2,4,5),true,(76601/250000)⟩, ⟨areaIndex (0,8,9),true,(153709/500000)⟩, ⟨areaIndex (0,3,5),true,(187577/500000)⟩,
   ⟨areaIndex (0,1,8),true,(154433/500000)⟩, ⟨areaIndex (0,1,3),true,(176303/500000)⟩, ⟨areaIndex (2,3,5),true,(711071/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(130939/1000000)⟩, ⟨areaIndex (5,7,8),true,(126021/1000000)⟩, ⟨areaIndex (2,7,8),true,(111221/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 4,[47, 38, 346, 345, 305],⟨areaIndex (1,2,3),true,(119681/1000000)⟩⟩, .regular ⟨.polynomial 42,[8, 326, 357, 346, 29],⟨areaIndex (1,3,8),true,(75173/500000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 326, 347, 336, 27],⟨areaIndex (1,3,9),true,(70597/500000)⟩⟩, .regular ⟨.polynomial 43,[11, 323, 18, 325, 16],⟨areaIndex (2,3,8),true,(136453/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[30, 331, 359, 349, 32],⟨areaIndex (1,4,5),true,(23543/200000)⟩⟩, .regular ⟨.polynomial 8,[5, 6, 349, 336, 277],⟨areaIndex (1,5,7),true,(114919/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[351, 25, 333, 18, 1, 363, 312],⟨areaIndex (0,4,7),true,(54367/500000)⟩⟩, .regular ⟨.polynomial 13,[327, 7, 345, 15, 5, 338, 23],⟨areaIndex (1,3,7),true,(27357/200000)⟩⟩,
   .regular ⟨.polynomial 50,[15, 339, 13, 73, 372, 23, 314],⟨areaIndex (0,2,7),true,(23769/250000)⟩⟩, .regular ⟨.polynomial 45,[16, 327, 14, 55, 373, 334, 315],⟨areaIndex (0,4,8),true,(15517/100000)⟩⟩,
   .regular ⟨.polynomial 17,[22, 367, 2],⟨areaIndex (0,1,3),true,(352651/1000000)⟩⟩, .regular ⟨.polynomial 21,[5, 349, 21],⟨areaIndex (1,5,8),true,(16697/50000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(16697/50000)⟩, ⟨areaIndex (0,1,3),true,(352651/1000000)⟩, ⟨areaIndex (0,4,8),true,(15517/100000)⟩,
   ⟨areaIndex (0,2,7),true,(23769/250000)⟩, ⟨areaIndex (1,3,7),true,(27357/200000)⟩, ⟨areaIndex (0,4,7),true,(54367/500000)⟩,
   ⟨areaIndex (1,5,7),true,(114919/1000000)⟩, ⟨areaIndex (1,4,5),true,(23543/200000)⟩, ⟨areaIndex (2,3,8),true,(136453/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(70597/500000)⟩, ⟨areaIndex (1,3,8),true,(75173/500000)⟩, ⟨areaIndex (1,2,3),true,(119681/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 24,[1],⟨areaIndex (0,3,4),false,(647349/1000000)⟩⟩, .regular ⟨.polynomial 25,[39],⟨areaIndex (1,3,4),false,(874543/1000000)⟩⟩,
   .support 46 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [20, 34] ⟨areaIndex (0,1,4),true,(15743/125000)⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[327, 347, 8, 6, 19, 24, 332],⟨areaIndex (7,8,9),true,(30359/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[38, 27, 368, 7, 371, 19, 334],⟨areaIndex (4,5,7),true,(120407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[4, 342, 7, 373, 6, 362],⟨areaIndex (1,3,8),true,(37591/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[5, 343, 8, 374, 3, 4],⟨areaIndex (1,4,8),false,(605171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[5, 62, 359, 11, 383, 24, 374],⟨areaIndex (0,5,7),true,(30751/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[6, 345, 66, 2, 384, 25, 375],⟨areaIndex (0,5,8),true,(94747/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[327, 343, 9, 3, 327],⟨areaIndex (1,5,8),false,(746807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[328, 344, 10, 4, 22, 294],⟨areaIndex (2,5,8),false,(672131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[1, 33, 361, 17, 22, 31, 19],⟨areaIndex (2,3,7),true,(195907/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(195907/1000000)⟩, ⟨areaIndex (2,5,8),false,(672131/1000000)⟩, ⟨areaIndex (1,5,8),false,(746807/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(94747/500000)⟩, ⟨areaIndex (0,5,7),true,(30751/250000)⟩, ⟨areaIndex (1,4,8),false,(605171/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(37591/250000)⟩, ⟨areaIndex (4,5,7),true,(120407/1000000)⟩, ⟨areaIndex (7,8,9),true,(30359/250000)⟩,
   ⟨areaIndex (0,1,4),true,(15743/125000)⟩, ⟨areaIndex (1,3,4),false,(874543/1000000)⟩, ⟨areaIndex (0,3,4),false,(647349/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[2, 34, 362, 18, 370, 26, 33],⟨areaIndex (2,7,9),true,(126123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[297, 26, 356, 1, 297],⟨areaIndex (3,5,7),false,(618093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[3, 36, 37, 357, 392, 390, 32],⟨areaIndex (0,1,7),true,(30717/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[327, 344, 346, 352, 3, 359, 2],⟨areaIndex (2,7,8),true,(27807/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[328, 345, 347, 353, 29, 11, 343],⟨areaIndex (5,7,8),true,(63011/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 0, 349, 351, 363, 31, 4],⟨areaIndex (2,8,9),true,(130951/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[2, 350],⟨areaIndex (2,3,5),true,(355539/500000)⟩⟩, .regular ⟨.polynomial 30,[4, 388, 23],⟨areaIndex (0,1,3),true,(352653/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[5, 384, 370],⟨areaIndex (0,1,8),true,(77217/250000)⟩⟩, .regular ⟨.polynomial 32,[389, 12, 355],⟨areaIndex (0,3,5),true,(187747/500000)⟩⟩,
   .regular ⟨.polynomial 33,[386, 385, 18],⟨areaIndex (0,8,9),true,(76859/250000)⟩⟩, .regular ⟨.polynomial 36,[367, 366, 18],⟨areaIndex (2,4,5),true,(306407/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(306407/1000000)⟩, ⟨areaIndex (0,8,9),true,(76859/250000)⟩, ⟨areaIndex (0,3,5),true,(187747/500000)⟩,
   ⟨areaIndex (0,1,8),true,(77217/250000)⟩, ⟨areaIndex (0,1,3),true,(352653/1000000)⟩, ⟨areaIndex (2,3,5),true,(355539/500000)⟩,
   ⟨areaIndex (2,8,9),true,(130951/1000000)⟩, ⟨areaIndex (5,7,8),true,(63011/500000)⟩, ⟨areaIndex (2,7,8),true,(27807/250000)⟩,
   ⟨areaIndex (0,1,7),true,(30717/250000)⟩, ⟨areaIndex (3,5,7),false,(618093/1000000)⟩, ⟨areaIndex (2,7,9),true,(126123/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 37,[367, 11, 351],⟨areaIndex (2,5,9),true,(312123/1000000)⟩⟩, .regular ⟨.polynomial 39,[359, 357, 8],⟨areaIndex (3,5,7),true,(156011/500000)⟩⟩,
   .regular ⟨.polynomial 41,[404, 33, 402, 85, 312],⟨areaIndex (1,2,5),true,(7953/62500)⟩⟩, .regular ⟨.polynomial 4,[86, 36, 385, 384, 344],⟨areaIndex (1,2,3),true,(14961/125000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 365, 396, 385, 27],⟨areaIndex (1,3,8),true,(30073/200000)⟩⟩, .regular ⟨.polynomial 43,[10, 361, 17, 363, 15],⟨areaIndex (2,3,8),true,(136467/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[27, 369, 397, 387, 29],⟨areaIndex (1,4,5),true,(23559/200000)⟩⟩, .regular ⟨.polynomial 8,[4, 5, 387, 374, 315],⟨areaIndex (1,5,7),true,(22987/200000)⟩⟩,
   .regular ⟨.polynomial 48,[389, 24, 371, 17, 1, 401, 350],⟨areaIndex (0,4,7),true,(6801/62500)⟩⟩, .regular ⟨.polynomial 13,[365, 6, 383, 14, 4, 376, 22],⟨areaIndex (1,3,7),true,(136801/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[14, 377, 12, 111, 410, 22, 352],⟨areaIndex (0,2,7),true,(95123/1000000)⟩⟩, .regular ⟨.polynomial 45,[15, 365, 13, 93, 411, 372, 353],⟨areaIndex (0,4,8),true,(155277/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(155277/1000000)⟩, ⟨areaIndex (0,2,7),true,(95123/1000000)⟩, ⟨areaIndex (1,3,7),true,(136801/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(6801/62500)⟩, ⟨areaIndex (1,5,7),true,(22987/200000)⟩, ⟨areaIndex (1,4,5),true,(23559/200000)⟩,
   ⟨areaIndex (2,3,8),true,(136467/1000000)⟩, ⟨areaIndex (1,3,8),true,(30073/200000)⟩, ⟨areaIndex (1,2,3),true,(14961/125000)⟩,
   ⟨areaIndex (1,2,5),true,(7953/62500)⟩, ⟨areaIndex (3,5,7),true,(156011/500000)⟩, ⟨areaIndex (2,5,9),true,(312123/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 17,[21, 405, 2],⟨areaIndex (0,1,3),true,(352669/1000000)⟩⟩, .regular ⟨.polynomial 21,[5, 387, 20],⟨areaIndex (1,5,8),true,(333957/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[1],⟨areaIndex (0,3,4),false,(647331/1000000)⟩⟩, .regular ⟨.polynomial 25,[36],⟨areaIndex (1,3,4),false,(109257/125000)⟩⟩,
   .support 46 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [19, 33] ⟨areaIndex (0,1,4),true,(15769/125000)⟩, .regular ⟨.polynomial 28,[17],⟨areaIndex (2,3,4),false,(693593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[366, 386, 9, 7, 19, 24, 371],⟨areaIndex (7,8,9),true,(30361/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, true⟩,[4, 380, 7, 411, 368, 367],⟨areaIndex (0,2,8),false,(181031/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[5, 381, 8, 412, 7, 401],⟨areaIndex (1,3,8),true,(150371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[5, 100, 397, 11, 421, 23, 412],⟨areaIndex (0,5,7),true,(123057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[6, 383, 104, 1, 422, 24, 413],⟨areaIndex (0,5,8),true,(5927/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[365, 381, 9, 2, 365],⟨areaIndex (1,5,8),false,(1867/2500)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(1867/2500)⟩, ⟨areaIndex (0,5,8),true,(5927/31250)⟩, ⟨areaIndex (0,5,7),true,(123057/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(150371/1000000)⟩, ⟨areaIndex (0,2,8),false,(181031/250000)⟩, ⟨areaIndex (7,8,9),true,(30361/250000)⟩,
   ⟨areaIndex (2,3,4),false,(693593/1000000)⟩, ⟨areaIndex (0,1,4),true,(15769/125000)⟩, ⟨areaIndex (1,3,4),false,(109257/125000)⟩,
   ⟨areaIndex (0,3,4),false,(647331/1000000)⟩, ⟨areaIndex (1,5,8),true,(333957/1000000)⟩, ⟨areaIndex (0,1,3),true,(352669/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[366, 382, 10, 3, 21, 332],⟨areaIndex (2,5,8),false,(16803/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[1, 32, 399, 17, 21, 30, 19],⟨areaIndex (2,3,7),true,(48979/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[2, 33, 400, 18, 408, 25, 32],⟨areaIndex (2,7,9),true,(7883/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[335, 25, 394, 1, 335],⟨areaIndex (3,5,7),false,(154521/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[3, 35, 36, 395, 430, 428, 31],⟨areaIndex (0,1,7),true,(122869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[365, 382, 384, 390, 3, 397, 2],⟨areaIndex (2,7,8),true,(11123/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[2, 37, 386, 388, 400, 29, 3],⟨areaIndex (2,8,9),true,(65477/500000)⟩⟩, .regular ⟨.polynomial 29,[1, 387],⟨areaIndex (2,3,5),true,(17777/25000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 425, 22],⟨areaIndex (0,1,3),true,(35267/100000)⟩⟩, .regular ⟨.polynomial 32,[425, 10, 391],⟨areaIndex (0,3,5),true,(23479/62500)⟩⟩,
   .regular ⟨.polynomial 33,[422, 421, 15],⟨areaIndex (0,8,9),true,(76861/250000)⟩⟩, .regular ⟨.polynomial 37,[402, 8, 386],⟨areaIndex (2,5,9),true,(4877/15625)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(4877/15625)⟩, ⟨areaIndex (0,8,9),true,(76861/250000)⟩, ⟨areaIndex (0,3,5),true,(23479/62500)⟩,
   ⟨areaIndex (0,1,3),true,(35267/100000)⟩, ⟨areaIndex (2,3,5),true,(17777/25000)⟩, ⟨areaIndex (2,8,9),true,(65477/500000)⟩,
   ⟨areaIndex (2,7,8),true,(11123/100000)⟩, ⟨areaIndex (0,1,7),true,(122869/1000000)⟩, ⟨areaIndex (3,5,7),false,(154521/250000)⟩,
   ⟨areaIndex (2,7,9),true,(7883/62500)⟩, ⟨areaIndex (2,3,7),true,(48979/250000)⟩, ⟨areaIndex (2,5,8),false,(16803/25000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 41,[438, 29, 436, 119, 346],⟨areaIndex (1,2,5),true,(127273/1000000)⟩⟩, .regular ⟨.polynomial 43,[5, 393, 11, 395, 9],⟨areaIndex (2,3,8),true,(136471/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[21, 401, 429, 419, 23],⟨areaIndex (1,4,5),true,(29457/250000)⟩⟩, .regular ⟨.polynomial 48,[420, 17, 402, 10, 0, 432, 381],⟨areaIndex (0,4,7),true,(13607/125000)⟩⟩,
   .regular ⟨.polynomial 13,[396, 3, 414, 8, 19, 407, 15],⟨areaIndex (1,3,7),true,(136807/1000000)⟩⟩, .regular ⟨.polynomial 50,[8, 408, 7, 142, 441, 15, 383],⟨areaIndex (0,2,7),true,(19029/200000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 396, 8, 124, 442, 403, 384],⟨areaIndex (0,4,8),true,(15533/100000)⟩⟩, .regular ⟨.polynomial 51,[11, 396, 7, 404, 413, 397, 352],⟨areaIndex (2,4,8),true,(131879/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[407, 13, 44, 399, 12, 397, 26],⟨areaIndex (5,8,9),true,(38497/250000)⟩⟩, .regular ⟨.polynomial 17,[16, 438, 4],⟨areaIndex (0,1,3),true,(88169/250000)⟩⟩,
   .regular ⟨.polynomial 52,[8, 2, 407],⟨areaIndex (2,3,4),true,(7227/20000)⟩⟩, .regular ⟨.polynomial 23,[405, 402, 2],⟨areaIndex (3,5,9),true,(84997/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(84997/250000)⟩, ⟨areaIndex (2,3,4),true,(7227/20000)⟩, ⟨areaIndex (0,1,3),true,(88169/250000)⟩,
   ⟨areaIndex (5,8,9),true,(38497/250000)⟩, ⟨areaIndex (2,4,8),true,(131879/1000000)⟩, ⟨areaIndex (0,4,8),true,(15533/100000)⟩,
   ⟨areaIndex (0,2,7),true,(19029/200000)⟩, ⟨areaIndex (1,3,7),true,(136807/1000000)⟩, ⟨areaIndex (0,4,7),true,(13607/125000)⟩,
   ⟨areaIndex (1,4,5),true,(29457/250000)⟩, ⟨areaIndex (2,3,8),true,(136471/1000000)⟩, ⟨areaIndex (1,2,5),true,(127273/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 24,[2],⟨areaIndex (0,3,4),false,(161831/250000)⟩⟩, .regular ⟨.polynomial 25,[32],⟨areaIndex (1,3,4),false,(109231/125000)⟩⟩,
   .regular ⟨.polynomial 28,[3],⟨areaIndex (2,4,5),false,(12773/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[399, 419, 11, 9, 16, 20, 404],⟨areaIndex (7,8,9),true,(121447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[32, 22, 440, 10, 443, 52, 406],⟨areaIndex (4,5,7),true,(15051/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[4, 414, 10, 445, 7, 434],⟨areaIndex (1,3,8),true,(75187/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[4, 415, 136, 0, 454, 20, 445],⟨areaIndex (0,5,8),true,(94873/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[4, 2, 422, 423, 425, 415, 7],⟨areaIndex (3,7,9),true,(156051/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[448, 1, 414],⟨areaIndex (0,3,5),true,(187873/500000)⟩⟩, .regular ⟨.polynomial 53,[450, 444, 1],⟨areaIndex (0,3,9),true,(342051/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[446, 445, 6],⟨areaIndex (0,8,9),true,(307447/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(307447/1000000)⟩, ⟨areaIndex (0,3,9),true,(342051/1000000)⟩, ⟨areaIndex (0,3,5),true,(187873/500000)⟩,
   ⟨areaIndex (3,7,9),true,(156051/1000000)⟩, ⟨areaIndex (0,5,8),true,(94873/500000)⟩, ⟨areaIndex (1,3,8),true,(75187/500000)⟩,
   ⟨areaIndex (4,5,7),true,(15051/125000)⟩, ⟨areaIndex (7,8,9),true,(121447/1000000)⟩, ⟨areaIndex (2,4,5),false,(12773/20000)⟩,
   ⟨areaIndex (1,3,4),false,(109231/125000)⟩, ⟨areaIndex (0,3,4),false,(161831/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (0,3,5),true,(187873/500000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(342051/1000000)⟩, ⟨areaIndex (0,8,9),true,(307447/1000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmmpllStage0
