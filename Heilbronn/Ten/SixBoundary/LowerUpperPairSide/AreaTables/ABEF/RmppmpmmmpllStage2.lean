module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage AB_EF/rmppmpmmmpLL-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmmpllStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(74741/200000)), ((21139/200000),(425521/1000000)), ((406669/1000000),(881577/1000000)), ((230957/500000),(907/1000)), ((21139/200000),(539337/1000000)), ((536229/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((39739/200000),(924619/2000000)), ((212863/1000000),(527253/1000000)), ((101643/250000),(907/1000)), ((108521/250000),(869189/1000000)), ((71/100),(1)), ((119863/1000000),(564949/1000000))]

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
   Bracket.fact (3,5,7) true, Bracket.fact (4,7,9) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,7),false,(270057950257/1000000000000)⟩,
   ⟨areaIndex (2,4,5),false,(4362862419/6250000000)⟩, ⟨areaIndex (2,3,5),false,(962179783/1000000000)⟩, ⟨areaIndex (2,3,4),false,(433157209/500000000)⟩,
   ⟨areaIndex (1,5,9),false,(190803456911/200000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(168796783911/200000000000)⟩, ⟨areaIndex (0,2,8),false,(193939433317/250000000000)⟩, ⟨areaIndex (0,2,4),false,(5253469293/6250000000)⟩,
   ⟨areaIndex (0,2,3),false,(168769121243/200000000000)⟩, ⟨areaIndex (0,1,8),false,(137447320541/250000000000)⟩, ⟨areaIndex (0,1,3),false,(120126644339/200000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(67733854917/200000000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(29419351133/100000000000)⟩,
   ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (270057950257/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (4362862419/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (190803456911/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (168796783911/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (193939433317/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (5253469293/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (137447320541/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (120126644339/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (67733854917/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 3 1 4 7 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 3 1 5 7 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 3 2 4 5 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 4 0 3 5 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 5 1 3 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 4 7 2 3 5 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 4 8 2 3 5 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 8 9 2 3 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,1,3,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,2,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,3,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,4,7,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,5,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,3,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,4,5,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (3,5,7,8)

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

def terms27 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms28 : SignedPoly := [((-1),[(1,4,8),(0,1,8)]), ((1023/1000),[(1,4,8)]), ((-1023/1000),[(0,4,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 5) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation32 : Relation := .fan (0,1,3) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,1,8) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,3,5) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,3,9) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (1,2,4) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,4,8) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (2,4,5) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,5,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (3,4,7) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (3,5,7) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 2 5 0 3 4 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (3,4,7,8)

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

def relation47 : Relation := .fan (0,3,4) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 0 7 1 3 4 5

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (1,5,8) 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 2 7 0 1 3 5

def clause52 : Clause := [(relation52.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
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
   clause30_holds S hs,
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   clause46_holds S hs,
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 37, 24],⟨areaIndex (2,5,8),false,(38809/50000)⟩⟩, .regular ⟨.polynomial 1,[70, 48, 67, 52, 18],⟨areaIndex (1,2,5),true,(1904/15625)⟩⟩,
   .regular ⟨.polynomial 2,[52, 48, 51, 50, 9],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 3,[42, 36, 41, 37, 6],⟨areaIndex (2,3,7),true,(129629/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[72, 31, 61, 52, 16],⟨areaIndex (1,3,8),true,(6701/62500)⟩⟩, .regular ⟨.polynomial 5,[68, 29, 62, 43, 16],⟨areaIndex (2,3,8),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 31, 53, 39, 10],⟨areaIndex (1,5,7),true,(102413/1000000)⟩⟩, .regular ⟨.polynomial 7,[51, 64, 48, 67, 50, 65, 24],⟨areaIndex (4,7,8),true,(110037/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 65, 49, 67, 50, 66, 25],⟨areaIndex (5,7,8),true,(6391/62500)⟩⟩, .regular ⟨.polynomial 9,[44, 67, 42, 69, 43, 68, 24],⟨areaIndex (4,5,7),true,(98821/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[69, 53, 34, 77, 67, 55, 19],⟨areaIndex (0,5,8),true,(109023/1000000)⟩⟩, .regular ⟨.polynomial 11,[33, 9, 52, 49, 6, 44, 10],⟨areaIndex (1,3,7),true,(553/5000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(553/5000)⟩, ⟨areaIndex (0,5,8),true,(109023/1000000)⟩, ⟨areaIndex (4,5,7),true,(98821/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(6391/62500)⟩, ⟨areaIndex (4,7,8),true,(110037/1000000)⟩, ⟨areaIndex (1,5,7),true,(102413/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(25703/250000)⟩, ⟨areaIndex (1,3,8),true,(6701/62500)⟩, ⟨areaIndex (2,3,7),true,(129629/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (1,2,5),true,(1904/15625)⟩, ⟨areaIndex (2,5,8),false,(38809/50000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[35, 46, 44, 40, 48, 2, 16],⟨areaIndex (4,7,9),true,(117419/1000000)⟩⟩, .regular ⟨.polynomial 13,[51, 32, 45, 40, 49, 33, 13],⟨areaIndex (2,4,8),true,(4871/40000)⟩⟩,
   .regular ⟨.polynomial 14,[43, 44, 49, 35, 52, 33, 19],⟨areaIndex (5,8,9),true,(28609/250000)⟩⟩, .regular ⟨.polynomial 15,[80, 73, 3],⟨areaIndex (0,1,3),true,(1483/5000)⟩⟩,
   .regular ⟨.polynomial 16,[77, 74, 12],⟨areaIndex (0,2,3),true,(315629/1000000)⟩⟩, .regular ⟨.polynomial 17,[74, 6, 41],⟨areaIndex (0,3,5),true,(295023/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[62, 59, 10],⟨areaIndex (1,4,8),true,(296037/1000000)⟩⟩, .regular ⟨.polynomial 19,[12, 60, 10],⟨areaIndex (1,5,8),true,(297669/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 6, 47],⟨areaIndex (2,3,4),true,(317587/1000000)⟩⟩, .regular ⟨.polynomial 21,[55, 54, 11],⟨areaIndex (2,4,5),true,(284821/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[46, 44, 13],⟨areaIndex (3,5,7),true,(4504/15625)⟩⟩, .regular ⟨.polynomial 23,[47, 44, 8],⟨areaIndex (3,5,9),true,(75109/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(75109/250000)⟩, ⟨areaIndex (3,5,7),true,(4504/15625)⟩, ⟨areaIndex (2,4,5),true,(284821/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(317587/1000000)⟩, ⟨areaIndex (1,5,8),true,(297669/1000000)⟩, ⟨areaIndex (1,4,8),true,(296037/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(295023/1000000)⟩, ⟨areaIndex (0,2,3),true,(315629/1000000)⟩, ⟨areaIndex (0,1,3),true,(1483/5000)⟩,
   ⟨areaIndex (5,8,9),true,(28609/250000)⟩, ⟨areaIndex (2,4,8),true,(4871/40000)⟩, ⟨areaIndex (4,7,9),true,(117419/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[8],⟨areaIndex (0,3,4),false,(3517/5000)⟩⟩, .regular ⟨.polynomial 25,[73],⟨areaIndex (0,1,4),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 26,[55],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .support 27 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [83, 44] ⟨areaIndex (1,3,9),true,(11519/100000)⟩,
   .support 28 ⟨areaIndex (1,4,8), areaIndex (0,1,8), areaIndex (0,4,8), (1023/1000)⟩ [9, 44] ⟨areaIndex (0,4,8),true,(68469/500000)⟩, .regular ⟨.polynomial 29,[58],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 30,[9],⟨areaIndex (2,4,5),false,(682413/1000000)⟩⟩, .regular ⟨.polynomial 30,[9],⟨areaIndex (2,3,4),false,(715179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[45, 63, 85, 93, 87, 10, 52],⟨areaIndex (4,5,7),true,(28999/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[8, 60, 4, 90, 50, 7],⟨areaIndex (0,1,8),false,(241133/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, true⟩,[9, 61, 5, 91, 49, 48],⟨areaIndex (0,2,8),false,(365921/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[10, 62, 6, 92, 19, 83],⟨areaIndex (1,3,8),true,(32743/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(32743/250000)⟩, ⟨areaIndex (0,2,8),false,(365921/500000)⟩, ⟨areaIndex (0,1,8),false,(241133/500000)⟩,
   ⟨areaIndex (4,5,7),true,(28999/250000)⟩, ⟨areaIndex (2,3,4),false,(715179/1000000)⟩, ⟨areaIndex (2,4,5),false,(682413/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,4,8),true,(68469/500000)⟩, ⟨areaIndex (1,3,9),true,(11519/100000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (0,3,4),false,(3517/5000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[11, 63, 7, 93, 103, 45],⟨areaIndex (1,4,8),false,(12877/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[48, 61, 26, 94, 20, 75],⟨areaIndex (2,3,8),true,(53341/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[48, 25, 90, 92, 107, 88, 87],⟨areaIndex (1,2,7),true,(112653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[48, 66, 20, 3, 105, 21, 94],⟨areaIndex (0,5,8),true,(79937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[48, 64, 20, 4, 48],⟨areaIndex (1,5,8),false,(766199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[49, 65, 21, 5, 39, 11],⟨areaIndex (2,5,8),false,(172599/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[50, 66, 22, 6, 91, 78, 74],⟨areaIndex (2,8,9),true,(58801/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[6, 35, 84, 87, 91, 7],⟨areaIndex (1,3,7),true,(119161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[3, 35, 85, 37, 41, 82, 6],⟨areaIndex (2,3,7),true,(173873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[4, 36, 86, 38, 94, 77, 2],⟨areaIndex (2,7,9),true,(7429/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[52, 64, 86, 39, 27, 66, 65],⟨areaIndex (4,7,8),true,(14099/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[17, 24, 80, 2, 17],⟨areaIndex (3,5,7),false,(640127/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(640127/1000000)⟩, ⟨areaIndex (4,7,8),true,(14099/125000)⟩, ⟨areaIndex (2,7,9),true,(7429/62500)⟩,
   ⟨areaIndex (2,3,7),true,(173873/1000000)⟩, ⟨areaIndex (1,3,7),true,(119161/1000000)⟩, ⟨areaIndex (2,8,9),true,(58801/500000)⟩,
   ⟨areaIndex (2,5,8),false,(172599/250000)⟩, ⟨areaIndex (1,5,8),false,(766199/1000000)⟩, ⟨areaIndex (0,5,8),true,(79937/500000)⟩,
   ⟨areaIndex (1,2,7),true,(112653/1000000)⟩, ⟨areaIndex (2,3,8),true,(53341/500000)⟩, ⟨areaIndex (1,4,8),false,(12877/20000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[17, 15, 81, 82, 84, 74, 24],⟨areaIndex (3,7,9),true,(146617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[7, 40, 80, 82, 118, 115, 113],⟨areaIndex (0,1,7),true,(23611/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[51, 69, 71, 77, 5, 84, 4],⟨areaIndex (2,7,8),true,(107303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[52, 70, 72, 78, 28, 18, 69],⟨areaIndex (5,7,8),true,(122247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, false⟩,[4, 0, 74, 76, 22, 54],⟨areaIndex (2,5,8),false,(682691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 1, 75, 77, 89, 85, 7],⟨areaIndex (2,8,9),true,(6189/50000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 76],⟨areaIndex (2,3,5),true,(707153/1000000)⟩⟩, .regular ⟨.polynomial 32,[5, 113, 11],⟨areaIndex (0,1,3),true,(41277/125000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 109, 97],⟨areaIndex (0,1,8),true,(60811/200000)⟩⟩, .regular ⟨.polynomial 34,[114, 17, 81],⟨areaIndex (0,3,5),true,(172937/500000)⟩⟩,
   .regular ⟨.polynomial 35,[116, 110, 9],⟨areaIndex (0,3,9),true,(332617/1000000)⟩⟩, .regular ⟨.polynomial 36,[20, 103, 93],⟨areaIndex (1,2,4),true,(298653/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(298653/1000000)⟩, ⟨areaIndex (0,3,9),true,(332617/1000000)⟩, ⟨areaIndex (0,3,5),true,(172937/500000)⟩,
   ⟨areaIndex (0,1,8),true,(60811/200000)⟩, ⟨areaIndex (0,1,3),true,(41277/125000)⟩, ⟨areaIndex (2,3,5),true,(707153/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(6189/50000)⟩, ⟨areaIndex (2,5,8),false,(682691/1000000)⟩, ⟨areaIndex (5,7,8),true,(122247/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(107303/1000000)⟩, ⟨areaIndex (0,1,7),true,(23611/200000)⟩, ⟨areaIndex (3,7,9),true,(146617/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[104, 101, 13],⟨areaIndex (1,4,8),true,(37349/125000)⟩⟩, .regular ⟨.polynomial 38,[95, 94, 28],⟨areaIndex (2,4,5),true,(75499/250000)⟩⟩,
   .regular ⟨.polynomial 39,[95, 16, 80],⟨areaIndex (2,5,9),true,(9527/31250)⟩⟩, .regular ⟨.polynomial 40,[90, 85, 16],⟨areaIndex (3,4,7),true,(37349/125000)⟩⟩,
   .regular ⟨.polynomial 41,[88, 86, 12],⟨areaIndex (3,5,7),true,(308247/1000000)⟩⟩, .regular ⟨.polynomial 42,[134, 120, 131, 127, 39],⟨areaIndex (0,2,5),true,(29419/250000)⟩⟩,
   .regular ⟨.polynomial 1,[135, 113, 132, 63, 83],⟨areaIndex (1,2,5),true,(123123/1000000)⟩⟩, .regular ⟨.polynomial 2,[7, 39, 116, 115, 74],⟨areaIndex (1,2,3),true,(110637/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[12, 95, 125, 116, 43],⟨areaIndex (1,3,8),true,(16927/125000)⟩⟩, .regular ⟨.polynomial 43,[14, 91, 24, 93, 21],⟨areaIndex (2,3,8),true,(63999/500000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 5, 117, 103, 40],⟨areaIndex (1,5,7),true,(113003/1000000)⟩⟩, .regular ⟨.polynomial 7,[115, 128, 112, 131, 10, 129, 88],⟨areaIndex (4,7,8),true,(56551/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(56551/500000)⟩, ⟨areaIndex (1,5,7),true,(113003/1000000)⟩, ⟨areaIndex (2,3,8),true,(63999/500000)⟩,
   ⟨areaIndex (1,3,8),true,(16927/125000)⟩, ⟨areaIndex (1,2,3),true,(110637/1000000)⟩, ⟨areaIndex (1,2,5),true,(123123/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(29419/250000)⟩, ⟨areaIndex (3,5,7),true,(308247/1000000)⟩, ⟨areaIndex (3,4,7),true,(37349/125000)⟩,
   ⟨areaIndex (2,5,9),true,(9527/31250)⟩, ⟨areaIndex (2,4,5),true,(75499/250000)⟩, ⟨areaIndex (1,4,8),true,(37349/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[132, 105, 8, 6, 130, 10, 42],⟨areaIndex (0,4,7),true,(104457/1000000)⟩⟩, .regular ⟨.polynomial 11,[95, 6, 114, 18, 4, 106, 20],⟨areaIndex (1,3,7),true,(131551/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[50, 108, 11, 10, 110, 41, 44],⟨areaIndex (4,7,9),true,(14313/100000)⟩⟩, .regular ⟨.polynomial 13,[20, 94, 12, 102, 111, 95, 48],⟨areaIndex (2,4,8),true,(130557/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[105, 22, 14, 97, 21, 95, 44],⟨areaIndex (5,8,9),true,(147323/1000000)⟩⟩, .regular ⟨.polynomial 15,[27, 135, 3],⟨areaIndex (0,1,3),true,(171303/500000)⟩⟩,
   .regular ⟨.polynomial 18,[122, 119, 6],⟨areaIndex (1,4,8),true,(149551/500000)⟩⟩, .regular ⟨.polynomial 19,[8, 120, 27],⟨areaIndex (1,5,8),true,(1313/4000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 4, 107],⟨areaIndex (2,3,4),true,(70311/200000)⟩⟩, .regular ⟨.polynomial 45,[108, 103, 9],⟨areaIndex (3,4,7),true,(149551/500000)⟩⟩,
   .regular ⟨.polynomial 23,[106, 103, 5],⟨areaIndex (3,5,9),true,(333323/1000000)⟩⟩, .regular ⟨.polynomial 24,[5],⟨areaIndex (0,3,4),false,(328697/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(328697/500000)⟩, ⟨areaIndex (3,5,9),true,(333323/1000000)⟩, ⟨areaIndex (3,4,7),true,(149551/500000)⟩,
   ⟨areaIndex (2,3,4),true,(70311/200000)⟩, ⟨areaIndex (1,5,8),true,(1313/4000)⟩, ⟨areaIndex (1,4,8),true,(149551/500000)⟩,
   ⟨areaIndex (0,1,3),true,(171303/500000)⟩, ⟨areaIndex (5,8,9),true,(147323/1000000)⟩, ⟨areaIndex (2,4,8),true,(130557/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(14313/100000)⟩, ⟨areaIndex (1,3,7),true,(131551/1000000)⟩, ⟨areaIndex (0,4,7),true,(104457/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.support 27 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [25, 101] ⟨areaIndex (1,3,9),true,(137327/1000000)⟩, .support 28 ⟨areaIndex (1,4,8), areaIndex (0,1,8), areaIndex (0,4,8), (1023/1000)⟩ [6, 51] ⟨areaIndex (0,4,8),true,(79049/500000)⟩,
   .support 46 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [29, 49] ⟨areaIndex (0,1,4),true,(11269/100000)⟩, .regular ⟨.polynomial 30,[6],⟨areaIndex (2,4,5),false,(129689/200000)⟩⟩,
   .regular ⟨.polynomial 30,[26],⟨areaIndex (2,3,4),false,(174501/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[54, 38, 142, 150, 144, 27, 109],⟨areaIndex (4,5,7),true,(59779/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[6, 117, 4, 147, 107, 64],⟨areaIndex (0,1,8),false,(236991/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, true⟩,[7, 118, 5, 148, 106, 105],⟨areaIndex (0,2,8),false,(181001/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[8, 119, 6, 149, 14, 140],⟨areaIndex (1,3,8),true,(73323/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[9, 120, 7, 150, 6, 102],⟨areaIndex (1,4,8),false,(625333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[104, 19, 146, 21, 163, 34, 143],⟨areaIndex (1,2,7),true,(11473/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[104, 13, 139, 21, 161, 37, 150],⟨areaIndex (0,5,7),true,(1864/15625)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(1864/15625)⟩, ⟨areaIndex (1,2,7),true,(11473/100000)⟩, ⟨areaIndex (1,4,8),false,(625333/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(73323/500000)⟩, ⟨areaIndex (0,2,8),false,(181001/250000)⟩, ⟨areaIndex (0,1,8),false,(236991/500000)⟩,
   ⟨areaIndex (4,5,7),true,(59779/500000)⟩, ⟨areaIndex (2,3,4),false,(174501/250000)⟩, ⟨areaIndex (2,4,5),false,(129689/200000)⟩,
   ⟨areaIndex (0,1,4),true,(11269/100000)⟩, ⟨areaIndex (0,4,8),true,(79049/500000)⟩, ⟨areaIndex (1,3,9),true,(137327/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[105, 123, 17, 3, 162, 38, 151],⟨areaIndex (0,5,8),true,(88787/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[105, 121, 17, 4, 105],⟨areaIndex (1,5,8),false,(30021/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[106, 122, 18, 5, 31, 68],⟨areaIndex (2,5,8),false,(8449/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[107, 123, 19, 6, 148, 135, 36],⟨areaIndex (2,8,9),true,(124377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[2, 48, 141, 29, 32, 45, 30],⟨areaIndex (2,3,7),true,(187167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[3, 49, 142, 30, 150, 38, 1],⟨areaIndex (2,7,9),true,(123977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[72, 37, 135, 1, 72],⟨areaIndex (3,5,7),false,(626833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[15, 13, 136, 137, 139, 129, 20],⟨areaIndex (3,7,9),true,(154143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[5, 52, 53, 137, 173, 170, 47],⟨areaIndex (0,1,7),true,(122039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[106, 124, 126, 132, 4, 139, 3],⟨areaIndex (2,7,8),true,(10977/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[107, 125, 127, 133, 41, 16, 124],⟨areaIndex (5,7,8),true,(125403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 0, 129, 131, 143, 44, 5],⟨areaIndex (2,8,9),true,(129029/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(129029/1000000)⟩, ⟨areaIndex (5,7,8),true,(125403/1000000)⟩, ⟨areaIndex (2,7,8),true,(10977/100000)⟩,
   ⟨areaIndex (0,1,7),true,(122039/1000000)⟩, ⟨areaIndex (3,7,9),true,(154143/1000000)⟩, ⟨areaIndex (3,5,7),false,(626833/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(123977/1000000)⟩, ⟨areaIndex (2,3,7),true,(187167/1000000)⟩, ⟨areaIndex (2,8,9),true,(124377/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(8449/12500)⟩, ⟨areaIndex (1,5,8),false,(30021/40000)⟩, ⟨areaIndex (0,5,8),true,(88787/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 31,[2, 130],⟨areaIndex (2,3,5),true,(35481/50000)⟩⟩, .regular ⟨.polynomial 32,[4, 167, 35],⟨areaIndex (0,1,3),true,(34659/100000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 163, 151],⟨areaIndex (0,1,8),true,(308039/1000000)⟩⟩, .regular ⟨.polynomial 47,[168, 25, 138],⟨areaIndex (0,3,4),true,(172049/500000)⟩⟩,
   .regular ⟨.polynomial 34,[169, 15, 136],⟨areaIndex (0,3,5),true,(181787/500000)⟩⟩, .regular ⟨.polynomial 35,[171, 165, 9],⟨areaIndex (0,3,9),true,(340143/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 158, 148],⟨areaIndex (1,2,4),true,(30073/100000)⟩⟩, .regular ⟨.polynomial 38,[149, 148, 25],⟨areaIndex (2,4,5),true,(152779/500000)⟩⟩,
   .regular ⟨.polynomial 39,[149, 14, 134],⟨areaIndex (2,5,9),true,(309977/1000000)⟩⟩, .regular ⟨.polynomial 41,[141, 139, 10],⟨areaIndex (3,5,7),true,(311403/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[187, 165, 184, 50, 135],⟨areaIndex (1,2,5),true,(124587/1000000)⟩⟩, .regular ⟨.polynomial 2,[4, 34, 168, 167, 126],⟨areaIndex (1,2,3),true,(118349/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(118349/1000000)⟩, ⟨areaIndex (1,2,5),true,(124587/1000000)⟩, ⟨areaIndex (3,5,7),true,(311403/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(309977/1000000)⟩, ⟨areaIndex (2,4,5),true,(152779/500000)⟩, ⟨areaIndex (1,2,4),true,(30073/100000)⟩,
   ⟨areaIndex (0,3,9),true,(340143/1000000)⟩, ⟨areaIndex (0,3,5),true,(181787/500000)⟩, ⟨areaIndex (0,3,4),true,(172049/500000)⟩,
   ⟨areaIndex (0,1,8),true,(308039/1000000)⟩, ⟨areaIndex (0,1,3),true,(34659/100000)⟩, ⟨areaIndex (2,3,5),true,(35481/50000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 4,[10, 147, 177, 168, 36],⟨areaIndex (1,3,8),true,(147209/1000000)⟩⟩, .regular ⟨.polynomial 43,[12, 143, 20, 145, 18],⟨areaIndex (2,3,8),true,(133051/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[35, 151, 177, 170, 38],⟨areaIndex (1,4,5),true,(2853/25000)⟩⟩, .regular ⟨.polynomial 6,[4, 5, 170, 156, 93],⟨areaIndex (1,5,7),true,(56967/500000)⟩⟩,
   .regular ⟨.polynomial 7,[168, 181, 165, 12, 45, 182, 141],⟨areaIndex (4,7,8),true,(11399/100000)⟩⟩, .regular ⟨.polynomial 49,[173, 29, 154, 20, 2, 183, 133],⟨areaIndex (0,4,7),true,(52897/500000)⟩⟩,
   .regular ⟨.polynomial 11,[148, 7, 167, 17, 5, 159, 27],⟨areaIndex (1,3,7),true,(135033/1000000)⟩⟩, .regular ⟨.polynomial 12,[44, 161, 10, 45, 163, 37, 97],⟨areaIndex (4,7,9),true,(148657/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[19, 147, 11, 155, 164, 148, 101],⟨areaIndex (2,4,8),true,(131453/1000000)⟩⟩, .regular ⟨.polynomial 14,[158, 21, 13, 150, 20, 148, 40],⟨areaIndex (5,8,9),true,(3049/20000)⟩⟩,
   .regular ⟨.polynomial 15,[25, 188, 3],⟨areaIndex (0,1,3),true,(43759/125000)⟩⟩, .regular ⟨.polynomial 18,[175, 172, 6],⟨areaIndex (1,4,8),true,(29999/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(29999/100000)⟩, ⟨areaIndex (0,1,3),true,(43759/125000)⟩, ⟨areaIndex (5,8,9),true,(3049/20000)⟩,
   ⟨areaIndex (2,4,8),true,(131453/1000000)⟩, ⟨areaIndex (4,7,9),true,(148657/1000000)⟩, ⟨areaIndex (1,3,7),true,(135033/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(52897/500000)⟩, ⟨areaIndex (4,7,8),true,(11399/100000)⟩, ⟨areaIndex (1,5,7),true,(56967/500000)⟩,
   ⟨areaIndex (1,4,5),true,(2853/25000)⟩, ⟨areaIndex (2,3,8),true,(133051/1000000)⟩, ⟨areaIndex (1,3,8),true,(147209/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 19,[8, 173, 25],⟨areaIndex (1,5,8),true,(332337/1000000)⟩⟩, .regular ⟨.polynomial 20,[11, 4, 160],⟨areaIndex (2,3,4),true,(5586/15625)⟩⟩,
   .regular ⟨.polynomial 45,[161, 156, 9],⟨areaIndex (3,4,7),true,(29999/100000)⟩⟩, .regular ⟨.polynomial 23,[159, 156, 5],⟨areaIndex (3,5,9),true,(6769/20000)⟩⟩,
   .regular ⟨.polynomial 24,[5],⟨areaIndex (0,3,4),false,(81241/125000)⟩⟩, .regular ⟨.polynomial 25,[50],⟨areaIndex (1,3,4),false,(88731/100000)⟩⟩,
   .support 27 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [24, 155] ⟨areaIndex (1,3,9),true,(28087/200000)⟩, .support 28 ⟨areaIndex (1,4,8), areaIndex (0,1,8), areaIndex (0,4,8), (1023/1000)⟩ [7, 48] ⟨areaIndex (0,4,8),true,(40249/250000)⟩,
   .support 46 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [29, 46] ⟨areaIndex (0,1,4),true,(59871/500000)⟩, .regular ⟨.polynomial 30,[7],⟨areaIndex (2,4,5),false,(10039/15625)⟩⟩,
   .regular ⟨.polynomial 30,[26],⟨areaIndex (2,3,4),false,(347221/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[51, 37, 196, 204, 198, 27, 163],⟨areaIndex (4,5,7),true,(120303/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(120303/1000000)⟩, ⟨areaIndex (2,3,4),false,(347221/500000)⟩, ⟨areaIndex (2,4,5),false,(10039/15625)⟩,
   ⟨areaIndex (0,1,4),true,(59871/500000)⟩, ⟨areaIndex (0,4,8),true,(40249/250000)⟩, ⟨areaIndex (1,3,9),true,(28087/200000)⟩,
   ⟨areaIndex (1,3,4),false,(88731/100000)⟩, ⟨areaIndex (0,3,4),false,(81241/125000)⟩, ⟨areaIndex (3,5,9),true,(6769/20000)⟩,
   ⟨areaIndex (3,4,7),true,(29999/100000)⟩, ⟨areaIndex (2,3,4),true,(5586/15625)⟩, ⟨areaIndex (1,5,8),true,(332337/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[7, 171, 4, 201, 161, 118],⟨areaIndex (0,1,8),false,(29533/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, true⟩,[8, 172, 5, 202, 160, 159],⟨areaIndex (0,2,8),false,(722627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[9, 173, 6, 203, 15, 194],⟨areaIndex (1,3,8),true,(149399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[10, 174, 7, 204, 6, 9],⟨areaIndex (1,4,8),false,(616241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[158, 20, 200, 22, 217, 33, 197],⟨areaIndex (1,2,7),true,(114949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[11, 14, 193, 22, 215, 36, 204],⟨areaIndex (0,5,7),true,(121359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[12, 177, 18, 3, 216, 37, 205],⟨areaIndex (0,5,8),true,(92239/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[159, 175, 18, 4, 159],⟨areaIndex (1,5,8),false,(186943/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[160, 176, 19, 5, 33, 122],⟨areaIndex (2,5,8),false,(33663/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[1, 46, 194, 29, 33, 44, 31],⟨areaIndex (2,3,7),true,(1553/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[2, 47, 195, 30, 203, 37, 46],⟨areaIndex (2,7,9),true,(62737/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[125, 37, 188, 1, 125],⟨areaIndex (3,5,7),false,(4959/8000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(4959/8000)⟩, ⟨areaIndex (2,7,9),true,(62737/500000)⟩, ⟨areaIndex (2,3,7),true,(1553/8000)⟩,
   ⟨areaIndex (2,5,8),false,(33663/50000)⟩, ⟨areaIndex (1,5,8),false,(186943/250000)⟩, ⟨areaIndex (0,5,8),true,(92239/500000)⟩,
   ⟨areaIndex (0,5,7),true,(121359/1000000)⟩, ⟨areaIndex (1,2,7),true,(114949/1000000)⟩, ⟨areaIndex (1,4,8),false,(616241/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(149399/1000000)⟩, ⟨areaIndex (0,2,8),false,(722627/1000000)⟩, ⟨areaIndex (0,1,8),false,(29533/62500)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 12, 189, 190, 192, 182, 20],⟨areaIndex (3,7,9),true,(155451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[4, 50, 51, 190, 226, 223, 46],⟨areaIndex (0,1,7),true,(7669/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[159, 177, 179, 185, 4, 192, 3],⟨areaIndex (2,7,8),true,(110903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[160, 178, 180, 186, 41, 15, 177],⟨areaIndex (5,7,8),true,(62963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 0, 182, 184, 196, 43, 5],⟨areaIndex (2,8,9),true,(5217/40000)⟩⟩, .regular ⟨.polynomial 31,[2, 183],⟨areaIndex (2,3,5),true,(710753/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 220, 35],⟨areaIndex (0,1,3),true,(350737/1000000)⟩⟩, .regular ⟨.polynomial 33,[5, 216, 204],⟨areaIndex (0,1,8),true,(9647/31250)⟩⟩,
   .regular ⟨.polynomial 47,[221, 24, 191],⟨areaIndex (0,3,4),true,(86749/250000)⟩⟩, .regular ⟨.polynomial 34,[222, 14, 189],⟨areaIndex (0,3,5),true,(185239/500000)⟩⟩,
   .regular ⟨.polynomial 35,[224, 218, 9],⟨areaIndex (0,3,9),true,(341451/1000000)⟩⟩, .regular ⟨.polynomial 36,[18, 211, 201],⟨areaIndex (1,2,4),true,(300949/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(300949/1000000)⟩, ⟨areaIndex (0,3,9),true,(341451/1000000)⟩, ⟨areaIndex (0,3,5),true,(185239/500000)⟩,
   ⟨areaIndex (0,3,4),true,(86749/250000)⟩, ⟨areaIndex (0,1,8),true,(9647/31250)⟩, ⟨areaIndex (0,1,3),true,(350737/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(710753/1000000)⟩, ⟨areaIndex (2,8,9),true,(5217/40000)⟩, ⟨areaIndex (5,7,8),true,(62963/500000)⟩,
   ⟨areaIndex (2,7,8),true,(110903/1000000)⟩, ⟨areaIndex (0,1,7),true,(7669/62500)⟩, ⟨areaIndex (3,7,9),true,(155451/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 50,[44, 209, 8],⟨areaIndex (1,5,8),true,(16643/50000)⟩⟩, .regular ⟨.polynomial 38,[203, 202, 25],⟨areaIndex (2,4,5),true,(306303/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[203, 15, 188],⟨areaIndex (2,5,9),true,(155737/500000)⟩⟩, .regular ⟨.polynomial 41,[195, 193, 11],⟨areaIndex (3,5,7),true,(155963/500000)⟩⟩,
   .regular ⟨.polynomial 51,[241, 49, 238, 4, 146],⟨areaIndex (1,2,5),true,(31537/250000)⟩⟩, .regular ⟨.polynomial 2,[5, 34, 222, 221, 180],⟨areaIndex (1,2,3),true,(29857/250000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 201, 231, 222, 37],⟨areaIndex (1,3,8),true,(74747/500000)⟩⟩, .regular ⟨.polynomial 43,[13, 197, 21, 199, 19],⟨areaIndex (2,3,8),true,(135759/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[35, 205, 231, 224, 39],⟨areaIndex (1,4,5),true,(2911/25000)⟩⟩, .regular ⟨.polynomial 6,[4, 5, 224, 210, 147],⟨areaIndex (1,5,7),true,(114543/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[222, 235, 219, 13, 46, 236, 195],⟨areaIndex (4,7,8),true,(7161/62500)⟩⟩, .regular ⟨.polynomial 8,[1, 236, 220, 13, 10, 237, 196],⟨areaIndex (5,7,8),true,(126637/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(126637/1000000)⟩, ⟨areaIndex (4,7,8),true,(7161/62500)⟩, ⟨areaIndex (1,5,7),true,(114543/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(2911/25000)⟩, ⟨areaIndex (2,3,8),true,(135759/1000000)⟩, ⟨areaIndex (1,3,8),true,(74747/500000)⟩,
   ⟨areaIndex (1,2,3),true,(29857/250000)⟩, ⟨areaIndex (1,2,5),true,(31537/250000)⟩, ⟨areaIndex (3,5,7),true,(155963/500000)⟩,
   ⟨areaIndex (2,5,9),true,(155737/500000)⟩, ⟨areaIndex (2,4,5),true,(306303/1000000)⟩, ⟨areaIndex (1,5,8),true,(16643/50000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 49,[228, 30, 209, 22, 3, 238, 188],⟨areaIndex (0,4,7),true,(336/3125)⟩⟩, .regular ⟨.polynomial 11,[203, 8, 222, 19, 6, 214, 28],⟨areaIndex (1,3,7),true,(68127/500000)⟩⟩,
   .regular ⟨.polynomial 52,[19, 215, 16, 33, 248, 28, 190],⟨areaIndex (0,2,7),true,(11773/125000)⟩⟩, .regular ⟨.polynomial 12,[47, 217, 12, 48, 219, 39, 153],⟨areaIndex (4,7,9),true,(75029/500000)⟩⟩,
   .regular ⟨.polynomial 13,[22, 203, 13, 211, 220, 204, 157],⟨areaIndex (2,4,8),true,(131763/1000000)⟩⟩, .regular ⟨.polynomial 14,[214, 24, 15, 206, 23, 204, 42],⟨areaIndex (5,8,9),true,(153671/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[28, 244, 4],⟨areaIndex (0,1,3),true,(175979/500000)⟩⟩, .regular ⟨.polynomial 18,[231, 228, 8],⟨areaIndex (1,4,8),true,(9393/31250)⟩⟩,
   .regular ⟨.polynomial 19,[10, 229, 8],⟨areaIndex (1,5,8),true,(16709/50000)⟩⟩, .regular ⟨.polynomial 20,[13, 4, 216],⟨areaIndex (2,3,4),true,(180261/500000)⟩⟩,
   .regular ⟨.polynomial 45,[217, 212, 11],⟨areaIndex (3,4,7),true,(9393/31250)⟩⟩, .regular ⟨.polynomial 22,[215, 213, 11],⟨areaIndex (3,5,7),true,(312637/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(312637/1000000)⟩, ⟨areaIndex (3,4,7),true,(9393/31250)⟩, ⟨areaIndex (2,3,4),true,(180261/500000)⟩,
   ⟨areaIndex (1,5,8),true,(16709/50000)⟩, ⟨areaIndex (1,4,8),true,(9393/31250)⟩, ⟨areaIndex (0,1,3),true,(175979/500000)⟩,
   ⟨areaIndex (5,8,9),true,(153671/1000000)⟩, ⟨areaIndex (2,4,8),true,(131763/1000000)⟩, ⟨areaIndex (4,7,9),true,(75029/500000)⟩,
   ⟨areaIndex (0,2,7),true,(11773/125000)⟩, ⟨areaIndex (1,3,7),true,(68127/500000)⟩, ⟨areaIndex (0,4,7),true,(336/3125)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 23,[216, 213, 6],⟨areaIndex (3,5,9),true,(339671/1000000)⟩⟩, .regular ⟨.polynomial 24,[6],⟨areaIndex (0,3,4),false,(324021/500000)⟩⟩,
   .regular ⟨.polynomial 25,[53],⟨areaIndex (1,3,4),false,(440129/500000)⟩⟩, .support 27 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [28, 212] ⟨areaIndex (1,3,9),true,(5639/40000)⟩,
   .support 28 ⟨areaIndex (1,4,8), areaIndex (0,1,8), areaIndex (0,4,8), (1023/1000)⟩ [8, 51] ⟨areaIndex (0,4,8),true,(80869/500000)⟩, .support 46 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [33, 49] ⟨areaIndex (0,1,4),true,(15343/125000)⟩,
   .regular ⟨.polynomial 30,[8],⟨areaIndex (2,4,5),false,(319739/500000)⟩⟩, .regular ⟨.polynomial 30,[29],⟨areaIndex (2,3,4),false,(693697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[54, 41, 253, 17, 255, 30, 220],⟨areaIndex (4,5,7),true,(120451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[7, 228, 4, 258, 218, 175],⟨areaIndex (0,1,8),false,(94431/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, true⟩,[8, 229, 5, 259, 217, 216],⟨areaIndex (0,2,8),false,(361137/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[9, 230, 6, 260, 16, 251],⟨areaIndex (1,3,8),true,(18763/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(18763/125000)⟩, ⟨areaIndex (0,2,8),false,(361137/500000)⟩, ⟨areaIndex (0,1,8),false,(94431/200000)⟩,
   ⟨areaIndex (4,5,7),true,(120451/1000000)⟩, ⟨areaIndex (2,3,4),false,(693697/1000000)⟩, ⟨areaIndex (2,4,5),false,(319739/500000)⟩,
   ⟨areaIndex (0,1,4),true,(15343/125000)⟩, ⟨areaIndex (0,4,8),true,(80869/500000)⟩, ⟨areaIndex (1,3,9),true,(5639/40000)⟩,
   ⟨areaIndex (1,3,4),false,(440129/500000)⟩, ⟨areaIndex (0,3,4),false,(324021/500000)⟩, ⟨areaIndex (3,5,9),true,(339671/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[10, 231, 7, 261, 6, 9],⟨areaIndex (1,4,8),false,(609993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[215, 21, 257, 24, 274, 37, 254],⟨areaIndex (1,2,7),true,(114973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[11, 15, 250, 24, 272, 40, 261],⟨areaIndex (0,5,7),true,(24463/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[12, 234, 19, 3, 273, 41, 262],⟨areaIndex (0,5,8),true,(46937/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[216, 232, 19, 4, 216],⟨areaIndex (1,5,8),false,(747067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[217, 233, 20, 5, 36, 179],⟨areaIndex (2,5,8),false,(168117/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[1, 30, 251, 32, 36, 48, 34],⟨areaIndex (2,3,7),true,(24443/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[2, 31, 252, 33, 260, 40, 50],⟨areaIndex (2,7,9),true,(25187/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[182, 20, 245, 1, 39, 259],⟨areaIndex (1,5,7),true,(57321/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[183, 21, 246, 2, 183],⟨areaIndex (3,5,7),false,(77307/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[15, 13, 247, 248, 250, 240, 21],⟨areaIndex (3,7,9),true,(155923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[5, 35, 56, 248, 284, 281, 51],⟨areaIndex (0,1,7),true,(122831/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(122831/1000000)⟩, ⟨areaIndex (3,7,9),true,(155923/1000000)⟩, ⟨areaIndex (3,5,7),false,(77307/125000)⟩,
   ⟨areaIndex (1,5,7),true,(57321/500000)⟩, ⟨areaIndex (2,7,9),true,(25187/200000)⟩, ⟨areaIndex (2,3,7),true,(24443/125000)⟩,
   ⟨areaIndex (2,5,8),false,(168117/250000)⟩, ⟨areaIndex (1,5,8),false,(747067/1000000)⟩, ⟨areaIndex (0,5,8),true,(46937/250000)⟩,
   ⟨areaIndex (0,5,7),true,(24463/200000)⟩, ⟨areaIndex (1,2,7),true,(114973/1000000)⟩, ⟨areaIndex (1,4,8),false,(609993/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[217, 235, 237, 243, 5, 250, 4],⟨areaIndex (2,7,8),true,(55577/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 37, 239, 241, 253, 46, 5],⟨areaIndex (2,8,9),true,(26161/200000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 240],⟨areaIndex (2,3,5),true,(177751/250000)⟩⟩, .regular ⟨.polynomial 32,[3, 277, 37],⟨areaIndex (0,1,3),true,(70417/200000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 273, 261],⟨areaIndex (0,1,8),true,(308831/1000000)⟩⟩, .regular ⟨.polynomial 47,[278, 24, 248],⟨areaIndex (0,3,4),true,(173869/500000)⟩⟩,
   .regular ⟨.polynomial 34,[279, 14, 246],⟨areaIndex (0,3,5),true,(93437/250000)⟩⟩, .regular ⟨.polynomial 35,[281, 275, 8],⟨areaIndex (0,3,9),true,(341923/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[18, 268, 258],⟨areaIndex (1,2,4),true,(300973/1000000)⟩⟩, .regular ⟨.polynomial 50,[12, 266, 45],⟨areaIndex (1,5,8),true,(334279/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[260, 259, 25],⟨areaIndex (2,4,5),true,(306451/1000000)⟩⟩, .regular ⟨.polynomial 39,[260, 15, 245],⟨areaIndex (2,5,9),true,(62387/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(62387/200000)⟩, ⟨areaIndex (2,4,5),true,(306451/1000000)⟩, ⟨areaIndex (1,5,8),true,(334279/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(300973/1000000)⟩, ⟨areaIndex (0,3,9),true,(341923/1000000)⟩, ⟨areaIndex (0,3,5),true,(93437/250000)⟩,
   ⟨areaIndex (0,3,4),true,(173869/500000)⟩, ⟨areaIndex (0,1,8),true,(308831/1000000)⟩, ⟨areaIndex (0,1,3),true,(70417/200000)⟩,
   ⟨areaIndex (2,3,5),true,(177751/250000)⟩, ⟨areaIndex (2,8,9),true,(26161/200000)⟩, ⟨areaIndex (2,7,8),true,(55577/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 51,[297, 51, 294, 3, 202],⟨areaIndex (1,2,5),true,(6343/50000)⟩⟩, .regular ⟨.polynomial 2,[4, 33, 278, 277, 236],⟨areaIndex (1,2,3),true,(59807/500000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 257, 287, 278, 36],⟨areaIndex (1,3,8),true,(75061/500000)⟩⟩, .regular ⟨.polynomial 43,[12, 253, 20, 255, 17],⟨areaIndex (2,3,8),true,(136321/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[34, 261, 287, 280, 38],⟨areaIndex (1,4,5),true,(11721/100000)⟩⟩, .regular ⟨.polynomial 6,[4, 41, 280, 266, 203],⟨areaIndex (1,5,7),true,(114887/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[278, 291, 275, 12, 46, 292, 251],⟨areaIndex (4,7,8),true,(57391/500000)⟩⟩, .regular ⟨.polynomial 8,[1, 292, 276, 12, 9, 293, 252],⟨areaIndex (5,7,8),true,(127417/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[284, 29, 265, 20, 3, 294, 244],⟨areaIndex (0,4,7),true,(54137/500000)⟩⟩, .regular ⟨.polynomial 11,[259, 8, 278, 18, 6, 270, 27],⟨areaIndex (1,3,7),true,(27327/200000)⟩⟩,
   .regular ⟨.polynomial 52,[18, 271, 15, 32, 304, 27, 246],⟨areaIndex (0,2,7),true,(5927/62500)⟩⟩, .regular ⟨.polynomial 12,[46, 273, 11, 48, 275, 38, 209],⟨areaIndex (4,7,9),true,(18819/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(18819/125000)⟩, ⟨areaIndex (0,2,7),true,(5927/62500)⟩, ⟨areaIndex (1,3,7),true,(27327/200000)⟩,
   ⟨areaIndex (0,4,7),true,(54137/500000)⟩, ⟨areaIndex (5,7,8),true,(127417/1000000)⟩, ⟨areaIndex (4,7,8),true,(57391/500000)⟩,
   ⟨areaIndex (1,5,7),true,(114887/1000000)⟩, ⟨areaIndex (1,4,5),true,(11721/100000)⟩, ⟨areaIndex (2,3,8),true,(136321/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(75061/500000)⟩, ⟨areaIndex (1,2,3),true,(59807/500000)⟩, ⟨areaIndex (1,2,5),true,(6343/50000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 13,[21, 259, 12, 267, 276, 260, 213],⟨areaIndex (2,4,8),true,(131847/1000000)⟩⟩, .regular ⟨.polynomial 14,[270, 23, 14, 262, 22, 260, 41],⟨areaIndex (5,8,9),true,(7697/50000)⟩⟩,
   .regular ⟨.polynomial 15,[26, 300, 4],⟨areaIndex (0,1,3),true,(176233/500000)⟩⟩, .regular ⟨.polynomial 18,[287, 284, 8],⟨areaIndex (1,4,8),true,(150391/500000)⟩⟩,
   .regular ⟨.polynomial 19,[10, 285, 8],⟨areaIndex (1,5,8),true,(41913/125000)⟩⟩, .regular ⟨.polynomial 20,[13, 4, 272],⟨areaIndex (2,3,4),true,(22573/62500)⟩⟩,
   .regular ⟨.polynomial 22,[270, 268, 10],⟨areaIndex (3,5,7),true,(313417/1000000)⟩⟩, .regular ⟨.polynomial 23,[271, 268, 5],⟨areaIndex (3,5,9),true,(16997/50000)⟩⟩,
   .regular ⟨.polynomial 24,[5],⟨areaIndex (0,3,4),false,(323767/500000)⟩⟩, .regular ⟨.polynomial 25,[51],⟨areaIndex (1,3,4),false,(109657/125000)⟩⟩,
   .support 27 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [26, 267] ⟨areaIndex (1,3,9),true,(14117/100000)⟩, .support 28 ⟨areaIndex (1,4,8), areaIndex (0,1,8), areaIndex (0,4,8), (1023/1000)⟩ [7, 49] ⟨areaIndex (0,4,8),true,(161959/1000000)⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(161959/1000000)⟩, ⟨areaIndex (1,3,9),true,(14117/100000)⟩, ⟨areaIndex (1,3,4),false,(109657/125000)⟩,
   ⟨areaIndex (0,3,4),false,(323767/500000)⟩, ⟨areaIndex (3,5,9),true,(16997/50000)⟩, ⟨areaIndex (3,5,7),true,(313417/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(22573/62500)⟩, ⟨areaIndex (1,5,8),true,(41913/125000)⟩, ⟨areaIndex (1,4,8),true,(150391/500000)⟩,
   ⟨areaIndex (0,1,3),true,(176233/500000)⟩, ⟨areaIndex (5,8,9),true,(7697/50000)⟩, ⟨areaIndex (2,4,8),true,(131847/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.support 46 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [31, 47] ⟨areaIndex (0,1,4),true,(124681/1000000)⟩, .regular ⟨.polynomial 30,[7],⟨areaIndex (2,4,5),false,(39927/62500)⟩⟩,
   .regular ⟨.polynomial 30,[27],⟨areaIndex (2,3,4),false,(693549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[52, 38, 308, 16, 310, 28, 275],⟨areaIndex (4,5,7),true,(120483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[7, 283, 4, 313, 273, 230],⟨areaIndex (0,1,8),false,(236027/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, true⟩,[8, 284, 5, 314, 272, 271],⟨areaIndex (0,2,8),false,(722179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[9, 285, 6, 315, 15, 306],⟨areaIndex (1,3,8),true,(30059/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[10, 286, 7, 316, 6, 9],⟨areaIndex (1,4,8),false,(607363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[270, 20, 312, 23, 329, 35, 309],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[11, 288, 17, 2, 327, 38, 316],⟨areaIndex (0,5,8),true,(189259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[270, 286, 17, 3, 270],⟨areaIndex (1,5,8),false,(186719/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[271, 287, 18, 4, 34, 233],⟨areaIndex (2,5,8),false,(336113/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(336113/500000)⟩, ⟨areaIndex (1,5,8),false,(186719/250000)⟩, ⟨areaIndex (0,5,8),true,(189259/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (1,4,8),false,(607363/1000000)⟩, ⟨areaIndex (1,3,8),true,(30059/200000)⟩,
   ⟨areaIndex (0,2,8),false,(722179/1000000)⟩, ⟨areaIndex (0,1,8),false,(236027/500000)⟩, ⟨areaIndex (4,5,7),true,(120483/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(693549/1000000)⟩, ⟨areaIndex (2,4,5),false,(39927/62500)⟩, ⟨areaIndex (0,1,4),true,(124681/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[1, 28, 305, 30, 34, 45, 32],⟨areaIndex (2,3,7),true,(195823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[2, 29, 306, 31, 314, 37, 47],⟨areaIndex (2,7,9),true,(31519/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[236, 19, 299, 1, 37, 313],⟨areaIndex (1,5,7),true,(28749/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[237, 20, 300, 2, 237],⟨areaIndex (3,5,7),false,(618177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 12, 301, 302, 304, 294, 20],⟨areaIndex (3,7,9),true,(78013/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[5, 33, 52, 302, 338, 335, 48],⟨areaIndex (0,1,7),true,(122859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[271, 289, 291, 297, 5, 304, 4],⟨areaIndex (2,7,8),true,(111211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 35, 293, 295, 307, 43, 5],⟨areaIndex (2,8,9),true,(130913/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 294],⟨areaIndex (2,3,5),true,(711061/1000000)⟩⟩, .regular ⟨.polynomial 32,[3, 331, 35],⟨areaIndex (0,1,3),true,(176247/500000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 327, 315],⟨areaIndex (0,1,8),true,(308859/1000000)⟩⟩, .regular ⟨.polynomial 47,[332, 23, 302],⟨areaIndex (0,3,4),true,(347959/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(347959/1000000)⟩, ⟨areaIndex (0,1,8),true,(308859/1000000)⟩, ⟨areaIndex (0,1,3),true,(176247/500000)⟩,
   ⟨areaIndex (2,3,5),true,(711061/1000000)⟩, ⟨areaIndex (2,8,9),true,(130913/1000000)⟩, ⟨areaIndex (2,7,8),true,(111211/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(122859/1000000)⟩, ⟨areaIndex (3,7,9),true,(78013/500000)⟩, ⟨areaIndex (3,5,7),false,(618177/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(28749/250000)⟩, ⟨areaIndex (2,7,9),true,(31519/250000)⟩, ⟨areaIndex (2,3,7),true,(195823/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 34,[333, 14, 300],⟨areaIndex (0,3,5),true,(375259/1000000)⟩⟩, .regular ⟨.polynomial 35,[335, 329, 8],⟨areaIndex (0,3,9),true,(171013/500000)⟩⟩,
   .regular ⟨.polynomial 36,[17, 322, 312],⟨areaIndex (1,2,4),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 50,[12, 320, 43],⟨areaIndex (1,5,8),true,(335413/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[314, 313, 24],⟨areaIndex (2,4,5),true,(306483/1000000)⟩⟩, .regular ⟨.polynomial 39,[314, 15, 299],⟨areaIndex (2,5,9),true,(78019/250000)⟩⟩,
   .regular ⟨.polynomial 51,[351, 49, 348, 3, 256],⟨areaIndex (1,2,5),true,(25419/200000)⟩⟩, .regular ⟨.polynomial 2,[4, 32, 332, 331, 290],⟨areaIndex (1,2,3),true,(374/3125)⟩⟩,
   .regular ⟨.polynomial 4,[10, 311, 341, 332, 35],⟨areaIndex (1,3,8),true,(150299/1000000)⟩⟩, .regular ⟨.polynomial 43,[12, 307, 20, 309, 17],⟨areaIndex (2,3,8),true,(136433/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[33, 315, 341, 334, 37],⟨areaIndex (1,4,5),true,(5879/50000)⟩⟩, .regular ⟨.polynomial 6,[4, 40, 334, 320, 257],⟨areaIndex (1,5,7),true,(115077/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(115077/1000000)⟩, ⟨areaIndex (1,4,5),true,(5879/50000)⟩, ⟨areaIndex (2,3,8),true,(136433/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(150299/1000000)⟩, ⟨areaIndex (1,2,3),true,(374/3125)⟩, ⟨areaIndex (1,2,5),true,(25419/200000)⟩,
   ⟨areaIndex (2,5,9),true,(78019/250000)⟩, ⟨areaIndex (2,4,5),true,(306483/1000000)⟩, ⟨areaIndex (1,5,8),true,(335413/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(12039/40000)⟩, ⟨areaIndex (0,3,9),true,(171013/500000)⟩, ⟨areaIndex (0,3,5),true,(375259/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 7,[332, 345, 329, 12, 44, 346, 305],⟨areaIndex (4,7,8),true,(3589/31250)⟩⟩, .regular ⟨.polynomial 8,[1, 346, 330, 12, 9, 347, 306],⟨areaIndex (5,7,8),true,(7991/62500)⟩⟩,
   .regular ⟨.polynomial 11,[312, 7, 331, 17, 5, 323, 26],⟨areaIndex (1,3,7),true,(136749/1000000)⟩⟩, .regular ⟨.polynomial 52,[17, 324, 14, 30, 357, 26, 299],⟨areaIndex (0,2,7),true,(95073/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[19, 311, 10, 319, 328, 312, 265],⟨areaIndex (2,4,8),true,(131871/1000000)⟩⟩, .regular ⟨.polynomial 14,[322, 21, 12, 314, 20, 312, 38],⟨areaIndex (5,8,9),true,(153999/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[24, 352, 3],⟨areaIndex (0,1,3),true,(11019/31250)⟩⟩, .regular ⟨.polynomial 18,[339, 336, 6],⟨areaIndex (1,4,8),true,(18803/62500)⟩⟩,
   .regular ⟨.polynomial 19,[8, 337, 6],⟨areaIndex (1,5,8),true,(335933/1000000)⟩⟩, .regular ⟨.polynomial 20,[11, 4, 324],⟨areaIndex (2,3,4),true,(45163/125000)⟩⟩,
   .regular ⟨.polynomial 22,[322, 320, 8],⟨areaIndex (3,5,7),true,(4904/15625)⟩⟩, .regular ⟨.polynomial 23,[323, 320, 5],⟨areaIndex (3,5,9),true,(339999/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(339999/1000000)⟩, ⟨areaIndex (3,5,7),true,(4904/15625)⟩, ⟨areaIndex (2,3,4),true,(45163/125000)⟩,
   ⟨areaIndex (1,5,8),true,(335933/1000000)⟩, ⟨areaIndex (1,4,8),true,(18803/62500)⟩, ⟨areaIndex (0,1,3),true,(11019/31250)⟩,
   ⟨areaIndex (5,8,9),true,(153999/1000000)⟩, ⟨areaIndex (2,4,8),true,(131871/1000000)⟩, ⟨areaIndex (0,2,7),true,(95073/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(136749/1000000)⟩, ⟨areaIndex (5,7,8),true,(7991/62500)⟩, ⟨areaIndex (4,7,8),true,(3589/31250)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 24,[5],⟨areaIndex (0,3,4),false,(20231/31250)⟩⟩, .regular ⟨.polynomial 25,[48],⟨areaIndex (1,3,4),false,(875319/1000000)⟩⟩,
   .support 27 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [24, 319] ⟨areaIndex (1,3,9),true,(35303/250000)⟩, .support 28 ⟨areaIndex (1,4,8), areaIndex (0,1,8), areaIndex (0,4,8), (1023/1000)⟩ [7, 46] ⟨areaIndex (0,4,8),true,(20253/125000)⟩,
   .support 46 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [29, 44] ⟨areaIndex (0,1,4),true,(125487/1000000)⟩, .regular ⟨.polynomial 30,[7],⟨areaIndex (2,4,5),false,(79837/125000)⟩⟩,
   .regular ⟨.polynomial 30,[25],⟨areaIndex (2,3,4),false,(693517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[49, 36, 360, 15, 362, 26, 327],⟨areaIndex (4,5,7),true,(120491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[7, 335, 4, 365, 325, 282],⟨areaIndex (0,1,8),false,(236013/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, true⟩,[8, 336, 5, 366, 324, 323],⟨areaIndex (0,2,8),false,(90269/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[9, 337, 6, 367, 15, 358],⟨areaIndex (1,3,8),true,(37587/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[10, 338, 7, 368, 6, 9],⟨areaIndex (1,4,8),false,(37863/62500)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(37863/62500)⟩, ⟨areaIndex (1,3,8),true,(37587/250000)⟩, ⟨areaIndex (0,2,8),false,(90269/125000)⟩,
   ⟨areaIndex (0,1,8),false,(236013/500000)⟩, ⟨areaIndex (4,5,7),true,(120491/1000000)⟩, ⟨areaIndex (2,3,4),false,(693517/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(79837/125000)⟩, ⟨areaIndex (0,1,4),true,(125487/1000000)⟩, ⟨areaIndex (0,4,8),true,(20253/125000)⟩,
   ⟨areaIndex (1,3,9),true,(35303/250000)⟩, ⟨areaIndex (1,3,4),false,(875319/1000000)⟩, ⟨areaIndex (0,3,4),false,(20231/31250)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[10, 339, 16, 1, 378, 35, 367],⟨areaIndex (0,5,8),true,(47503/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[321, 337, 16, 2, 321],⟨areaIndex (1,5,8),false,(746823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[322, 338, 17, 3, 31, 284],⟨areaIndex (2,5,8),false,(168039/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[1, 25, 356, 27, 31, 42, 29],⟨areaIndex (2,3,7),true,(3061/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[2, 26, 357, 28, 365, 34, 44],⟨areaIndex (2,7,9),true,(63061/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[287, 18, 350, 1, 34, 364],⟨areaIndex (1,5,7),true,(115139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[288, 19, 351, 2, 288],⟨areaIndex (3,5,7),false,(38631/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[13, 11, 352, 353, 355, 345, 19],⟨areaIndex (3,7,9),true,(9753/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[5, 30, 49, 353, 389, 386, 45],⟨areaIndex (0,1,7),true,(61433/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[322, 340, 342, 348, 5, 355, 4],⟨areaIndex (2,7,8),true,(27807/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 32, 344, 346, 358, 40, 5],⟨areaIndex (2,8,9),true,(65473/500000)⟩⟩, .regular ⟨.polynomial 31,[1, 345],⟨areaIndex (2,3,5),true,(355539/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(355539/500000)⟩, ⟨areaIndex (2,8,9),true,(65473/500000)⟩, ⟨areaIndex (2,7,8),true,(27807/250000)⟩,
   ⟨areaIndex (0,1,7),true,(61433/500000)⟩, ⟨areaIndex (3,7,9),true,(9753/62500)⟩, ⟨areaIndex (3,5,7),false,(38631/62500)⟩,
   ⟨areaIndex (1,5,7),true,(115139/1000000)⟩, ⟨areaIndex (2,7,9),true,(63061/500000)⟩, ⟨areaIndex (2,3,7),true,(3061/15625)⟩,
   ⟨areaIndex (2,5,8),false,(168039/250000)⟩, ⟨areaIndex (1,5,8),false,(746823/1000000)⟩, ⟨areaIndex (0,5,8),true,(47503/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 32,[3, 382, 33],⟨areaIndex (0,1,3),true,(70523/200000)⟩⟩, .regular ⟨.polynomial 33,[4, 378, 366],⟨areaIndex (0,1,8),true,(154433/500000)⟩⟩,
   .regular ⟨.polynomial 47,[383, 22, 353],⟨areaIndex (0,3,4),true,(43503/125000)⟩⟩, .regular ⟨.polynomial 34,[384, 14, 351],⟨areaIndex (0,3,5),true,(94003/250000)⟩⟩,
   .regular ⟨.polynomial 35,[386, 380, 8],⟨areaIndex (0,3,9),true,(10689/31250)⟩⟩, .regular ⟨.polynomial 50,[11, 370, 39],⟨areaIndex (1,5,8),true,(67199/200000)⟩⟩,
   .regular ⟨.polynomial 38,[364, 363, 22],⟨areaIndex (2,4,5),true,(306491/1000000)⟩⟩, .regular ⟨.polynomial 39,[364, 14, 349],⟨areaIndex (2,5,9),true,(156061/500000)⟩⟩,
   .regular ⟨.polynomial 51,[401, 45, 398, 53, 306],⟨areaIndex (1,2,5),true,(127207/1000000)⟩⟩, .regular ⟨.polynomial 2,[54, 30, 382, 381, 340],⟨areaIndex (1,2,3),true,(59847/500000)⟩⟩,
   .regular ⟨.polynomial 4,[9, 361, 391, 382, 33],⟨areaIndex (1,3,8),true,(150349/1000000)⟩⟩, .regular ⟨.polynomial 43,[11, 357, 19, 359, 16],⟨areaIndex (2,3,8),true,(68233/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(68233/500000)⟩, ⟨areaIndex (1,3,8),true,(150349/1000000)⟩, ⟨areaIndex (1,2,3),true,(59847/500000)⟩,
   ⟨areaIndex (1,2,5),true,(127207/1000000)⟩, ⟨areaIndex (2,5,9),true,(156061/500000)⟩, ⟨areaIndex (2,4,5),true,(306491/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(67199/200000)⟩, ⟨areaIndex (0,3,9),true,(10689/31250)⟩, ⟨areaIndex (0,3,5),true,(94003/250000)⟩,
   ⟨areaIndex (0,3,4),true,(43503/125000)⟩, ⟨areaIndex (0,1,8),true,(154433/500000)⟩, ⟨areaIndex (0,1,3),true,(70523/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 48,[31, 365, 391, 384, 35],⟨areaIndex (1,4,5),true,(58861/500000)⟩⟩, .regular ⟨.polynomial 6,[4, 38, 384, 370, 307],⟨areaIndex (1,5,7),true,(57589/500000)⟩⟩,
   .regular ⟨.polynomial 7,[382, 395, 379, 11, 42, 396, 355],⟨areaIndex (4,7,8),true,(28717/250000)⟩⟩, .regular ⟨.polynomial 8,[1, 396, 380, 11, 9, 397, 356],⟨areaIndex (5,7,8),true,(64039/500000)⟩⟩,
   .regular ⟨.polynomial 11,[362, 7, 381, 16, 5, 373, 25],⟨areaIndex (1,3,7),true,(34197/250000)⟩⟩, .regular ⟨.polynomial 52,[16, 374, 13, 80, 407, 25, 349],⟨areaIndex (0,2,7),true,(95179/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[18, 361, 10, 369, 378, 362, 315],⟨areaIndex (2,4,8),true,(65939/500000)⟩⟩, .regular ⟨.polynomial 14,[372, 20, 12, 364, 19, 362, 36],⟨areaIndex (5,8,9),true,(77007/500000)⟩⟩,
   .regular ⟨.polynomial 15,[23, 402, 3],⟨areaIndex (0,1,3),true,(176327/500000)⟩⟩, .regular ⟨.polynomial 18,[389, 386, 6],⟨areaIndex (1,4,8),true,(75217/250000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 387, 6],⟨areaIndex (1,5,8),true,(5254/15625)⟩⟩, .regular ⟨.polynomial 20,[11, 4, 374],⟨areaIndex (2,3,4),true,(5646/15625)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(5646/15625)⟩, ⟨areaIndex (1,5,8),true,(5254/15625)⟩, ⟨areaIndex (1,4,8),true,(75217/250000)⟩,
   ⟨areaIndex (0,1,3),true,(176327/500000)⟩, ⟨areaIndex (5,8,9),true,(77007/500000)⟩, ⟨areaIndex (2,4,8),true,(65939/500000)⟩,
   ⟨areaIndex (0,2,7),true,(95179/1000000)⟩, ⟨areaIndex (1,3,7),true,(34197/250000)⟩, ⟨areaIndex (5,7,8),true,(64039/500000)⟩,
   ⟨areaIndex (4,7,8),true,(28717/250000)⟩, ⟨areaIndex (1,5,7),true,(57589/500000)⟩, ⟨areaIndex (1,4,5),true,(58861/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 22,[372, 370, 8],⟨areaIndex (3,5,7),true,(157039/500000)⟩⟩, .regular ⟨.polynomial 23,[373, 370, 5],⟨areaIndex (3,5,9),true,(170007/500000)⟩⟩,
   .regular ⟨.polynomial 24,[5],⟨areaIndex (0,3,4),false,(323673/500000)⟩⟩, .regular ⟨.polynomial 25,[46],⟨areaIndex (1,3,4),false,(874513/1000000)⟩⟩,
   .support 27 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [23, 369] ⟨areaIndex (1,3,9),true,(141221/1000000)⟩, .support 28 ⟨areaIndex (1,4,8), areaIndex (0,1,8), areaIndex (0,4,8), (1023/1000)⟩ [7, 44] ⟨areaIndex (0,4,8),true,(162043/1000000)⟩,
   .support 46 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [28, 42] ⟨areaIndex (0,1,4),true,(125959/1000000)⟩, .regular ⟨.polynomial 30,[7],⟨areaIndex (2,4,5),false,(9979/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[46, 34, 409, 14, 411, 25, 376],⟨areaIndex (4,5,7),true,(120493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[6, 384, 3, 414, 374, 331],⟨areaIndex (0,1,8),false,(472017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, true⟩,[7, 385, 4, 415, 373, 372],⟨areaIndex (0,2,8),false,(22567/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[8, 386, 5, 416, 14, 407],⟨areaIndex (1,3,8),true,(30073/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(30073/200000)⟩, ⟨areaIndex (0,2,8),false,(22567/31250)⟩, ⟨areaIndex (0,1,8),false,(472017/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(120493/1000000)⟩, ⟨areaIndex (2,4,5),false,(9979/15625)⟩, ⟨areaIndex (0,1,4),true,(125959/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(162043/1000000)⟩, ⟨areaIndex (1,3,9),true,(141221/1000000)⟩, ⟨areaIndex (1,3,4),false,(874513/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(323673/500000)⟩, ⟨areaIndex (3,5,9),true,(170007/500000)⟩, ⟨areaIndex (3,5,7),true,(157039/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[9, 387, 6, 417, 5, 8],⟨areaIndex (1,4,8),false,(605147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[9, 388, 15, 1, 427, 33, 416],⟨areaIndex (0,5,8),true,(190367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[370, 386, 15, 2, 370],⟨areaIndex (1,5,8),false,(373403/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[371, 387, 16, 3, 30, 333],⟨areaIndex (2,5,8),false,(672129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[1, 24, 405, 26, 30, 40, 28],⟨areaIndex (2,3,7),true,(7837/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[2, 25, 406, 27, 414, 33, 42],⟨areaIndex (2,7,9),true,(126139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[336, 17, 399, 1, 33, 413],⟨areaIndex (1,5,7),true,(115209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[337, 18, 400, 2, 337],⟨areaIndex (3,5,7),false,(24723/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[12, 11, 401, 402, 404, 394, 18],⟨areaIndex (3,7,9),true,(78027/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[5, 29, 47, 402, 438, 435, 43],⟨areaIndex (0,1,7),true,(30717/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[371, 389, 391, 397, 5, 404, 4],⟨areaIndex (2,7,8),true,(111233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 31, 393, 395, 47, 6],⟨areaIndex (2,3,8),true,(68237/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(68237/500000)⟩, ⟨areaIndex (2,7,8),true,(111233/1000000)⟩, ⟨areaIndex (0,1,7),true,(30717/250000)⟩,
   ⟨areaIndex (3,7,9),true,(78027/500000)⟩, ⟨areaIndex (3,5,7),false,(24723/40000)⟩, ⟨areaIndex (1,5,7),true,(115209/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(126139/1000000)⟩, ⟨areaIndex (2,3,7),true,(7837/40000)⟩, ⟨areaIndex (2,5,8),false,(672129/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(373403/500000)⟩, ⟨areaIndex (0,5,8),true,(190367/1000000)⟩, ⟨areaIndex (1,4,8),false,(605147/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 32, 394, 396, 408, 40, 6],⟨areaIndex (2,8,9),true,(130957/1000000)⟩⟩, .regular ⟨.polynomial 31,[2, 395],⟨areaIndex (2,3,5),true,(711083/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 432, 33],⟨areaIndex (0,1,3),true,(22041/62500)⟩⟩, .regular ⟨.polynomial 33,[5, 428, 416],⟨areaIndex (0,1,8),true,(77217/250000)⟩⟩,
   .regular ⟨.polynomial 47,[433, 22, 403],⟨areaIndex (0,3,4),true,(348043/1000000)⟩⟩, .regular ⟨.polynomial 34,[434, 15, 401],⟨areaIndex (0,3,5),true,(376367/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[436, 430, 9],⟨areaIndex (0,3,9),true,(171027/500000)⟩⟩, .regular ⟨.polynomial 50,[12, 420, 39],⟨areaIndex (1,5,8),true,(336287/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[414, 413, 23],⟨areaIndex (2,4,5),true,(306493/1000000)⟩⟩, .regular ⟨.polynomial 39,[414, 15, 399],⟨areaIndex (2,5,9),true,(312139/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[451, 45, 448, 103, 356],⟨areaIndex (1,2,5),true,(127251/1000000)⟩⟩, .regular ⟨.polynomial 2,[104, 30, 432, 431, 390],⟨areaIndex (1,2,3),true,(119697/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(119697/1000000)⟩, ⟨areaIndex (1,2,5),true,(127251/1000000)⟩, ⟨areaIndex (2,5,9),true,(312139/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(306493/1000000)⟩, ⟨areaIndex (1,5,8),true,(336287/1000000)⟩, ⟨areaIndex (0,3,9),true,(171027/500000)⟩,
   ⟨areaIndex (0,3,5),true,(376367/1000000)⟩, ⟨areaIndex (0,3,4),true,(348043/1000000)⟩, ⟨areaIndex (0,1,8),true,(77217/250000)⟩,
   ⟨areaIndex (0,1,3),true,(22041/62500)⟩, ⟨areaIndex (2,3,5),true,(711083/1000000)⟩, ⟨areaIndex (2,8,9),true,(130957/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 4,[9, 411, 441, 432, 33],⟨areaIndex (1,3,8),true,(75183/500000)⟩⟩, .regular ⟨.polynomial 48,[30, 414, 440, 433, 34],⟨areaIndex (1,4,5),true,(58899/500000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 37, 433, 419, 356],⟨areaIndex (1,5,7),true,(14403/125000)⟩⟩, .regular ⟨.polynomial 7,[431, 444, 428, 10, 41, 445, 404],⟨areaIndex (4,7,8),true,(57437/500000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 445, 429, 10, 8, 446, 405],⟨areaIndex (5,7,8),true,(25637/200000)⟩⟩, .regular ⟨.polynomial 11,[411, 6, 430, 15, 4, 422, 25],⟨areaIndex (1,3,7),true,(68401/500000)⟩⟩,
   .regular ⟨.polynomial 52,[15, 423, 12, 129, 456, 25, 398],⟨areaIndex (0,2,7),true,(47613/500000)⟩⟩, .regular ⟨.polynomial 15,[21, 449, 1],⟨areaIndex (0,1,3),true,(35267/100000)⟩⟩,
   .regular ⟨.polynomial 18,[436, 433, 4],⟨areaIndex (1,4,8),true,(150437/500000)⟩⟩, .regular ⟨.polynomial 19,[6, 434, 4],⟨areaIndex (1,5,8),true,(336409/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[418, 416, 5],⟨areaIndex (3,5,7),true,(62837/200000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (0,3,4),false,(64733/100000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(64733/100000)⟩, ⟨areaIndex (3,5,7),true,(62837/200000)⟩, ⟨areaIndex (1,5,8),true,(336409/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(150437/500000)⟩, ⟨areaIndex (0,1,3),true,(35267/100000)⟩, ⟨areaIndex (0,2,7),true,(47613/500000)⟩,
   ⟨areaIndex (1,3,7),true,(68401/500000)⟩, ⟨areaIndex (5,7,8),true,(25637/200000)⟩, ⟨areaIndex (4,7,8),true,(57437/500000)⟩,
   ⟨areaIndex (1,5,7),true,(14403/125000)⟩, ⟨areaIndex (1,4,5),true,(58899/500000)⟩, ⟨areaIndex (1,3,8),true,(75183/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 25,[41],⟨areaIndex (1,3,4),false,(874041/1000000)⟩⟩, .support 27 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [18, 414] ⟨areaIndex (1,3,9),true,(17653/125000)⟩,
   .support 28 ⟨areaIndex (1,4,8), areaIndex (0,1,8), areaIndex (0,4,8), (1023/1000)⟩ [5, 40] ⟨areaIndex (0,4,8),true,(162049/1000000)⟩, .support 46 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [23, 38] ⟨areaIndex (0,1,4),true,(126159/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[41, 29, 453, 9, 455, 19, 420],⟨areaIndex (4,5,7),true,(60247/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[5, 428, 2, 458, 418, 375],⟨areaIndex (0,1,8),false,(472013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[6, 429, 3, 459, 10, 450],⟨areaIndex (1,3,8),true,(37593/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[6, 430, 10, 0, 469, 25, 458],⟨areaIndex (0,5,8),true,(11909/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[412, 428, 10, 1, 412],⟨areaIndex (1,5,8),false,(746799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[413, 429, 11, 2, 22, 375],⟨areaIndex (2,5,8),false,(672119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[1, 17, 447, 19, 22, 32, 34],⟨areaIndex (2,3,7),true,(195931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[2, 18, 448, 20, 456, 25, 34],⟨areaIndex (2,7,9),true,(63073/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(63073/500000)⟩, ⟨areaIndex (2,3,7),true,(195931/1000000)⟩, ⟨areaIndex (2,5,8),false,(672119/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(746799/1000000)⟩, ⟨areaIndex (0,5,8),true,(11909/62500)⟩, ⟨areaIndex (1,3,8),true,(37593/250000)⟩,
   ⟨areaIndex (0,1,8),false,(472013/1000000)⟩, ⟨areaIndex (4,5,7),true,(60247/500000)⟩, ⟨areaIndex (0,1,4),true,(126159/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(162049/1000000)⟩, ⟨areaIndex (1,3,9),true,(17653/125000)⟩, ⟨areaIndex (1,3,4),false,(874041/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[378, 13, 441, 1, 25, 455],⟨areaIndex (1,5,7),true,(115239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[379, 14, 442, 2, 379],⟨areaIndex (3,5,7),false,(618069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[4, 21, 39, 443, 479, 476, 34],⟨areaIndex (0,1,7),true,(122869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[412, 430, 432, 438, 4, 445, 3],⟨areaIndex (2,7,8),true,(22247/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 23, 434, 436, 38, 5],⟨areaIndex (2,3,8),true,(136477/1000000)⟩⟩, .regular ⟨.polynomial 31,[1, 435],⟨areaIndex (2,3,5),true,(142217/200000)⟩⟩,
   .regular ⟨.polynomial 47,[471, 15, 441],⟨areaIndex (0,3,4),true,(348049/1000000)⟩⟩, .regular ⟨.polynomial 34,[472, 11, 439],⟨areaIndex (0,3,5),true,(11767/31250)⟩⟩,
   .regular ⟨.polynomial 50,[7, 457, 27],⟨areaIndex (1,5,8),true,(42053/125000)⟩⟩, .regular ⟨.polynomial 38,[451, 450, 16],⟨areaIndex (2,4,5),true,(153247/500000)⟩⟩,
   .regular ⟨.polynomial 51,[487, 32, 484, 139, 392],⟨areaIndex (1,2,5),true,(63637/500000)⟩⟩, .regular ⟨.polynomial 2,[140, 21, 468, 467, 426],⟨areaIndex (1,2,3),true,(59849/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(59849/500000)⟩, ⟨areaIndex (1,2,5),true,(63637/500000)⟩, ⟨areaIndex (2,4,5),true,(153247/500000)⟩,
   ⟨areaIndex (1,5,8),true,(42053/125000)⟩, ⟨areaIndex (0,3,5),true,(11767/31250)⟩, ⟨areaIndex (0,3,4),true,(348049/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(142217/200000)⟩, ⟨areaIndex (2,3,8),true,(136477/1000000)⟩, ⟨areaIndex (2,7,8),true,(22247/200000)⟩,
   ⟨areaIndex (0,1,7),true,(122869/1000000)⟩, ⟨areaIndex (3,5,7),false,(618069/1000000)⟩, ⟨areaIndex (1,5,7),true,(115239/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 48,[20, 449, 475, 468, 24],⟨areaIndex (1,4,5),true,(117829/1000000)⟩⟩, .regular ⟨.polynomial 6,[2, 26, 468, 454, 391],⟨areaIndex (1,5,7),true,(115247/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[466, 479, 463, 7, 29, 480, 439],⟨areaIndex (4,7,8),true,(28719/250000)⟩⟩, .regular ⟨.polynomial 8,[1, 480, 464, 7, 6, 481, 440],⟨areaIndex (5,7,8),true,(128237/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[446, 5, 465, 10, 21, 457, 18],⟨areaIndex (1,3,7),true,(136809/1000000)⟩⟩, .regular ⟨.polynomial 15,[14, 483, 0],⟨areaIndex (0,1,3),true,(176339/500000)⟩⟩,
   .regular ⟨.polynomial 18,[470, 467, 3],⟨areaIndex (1,4,8),true,(75219/250000)⟩⟩, .regular ⟨.polynomial 19,[5, 468, 3],⟨areaIndex (1,5,8),true,(84121/250000)⟩⟩,
   .regular ⟨.polynomial 22,[452, 450, 4],⟨areaIndex (3,5,7),true,(314237/1000000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (0,3,4),false,(323661/500000)⟩⟩,
   .regular ⟨.polynomial 25,[30],⟨areaIndex (1,3,4),false,(873841/1000000)⟩⟩, .support 28 ⟨areaIndex (1,4,8), areaIndex (0,1,8), areaIndex (0,4,8), (1023/1000)⟩ [4, 29] ⟨areaIndex (0,4,8),true,(162051/1000000)⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(162051/1000000)⟩, ⟨areaIndex (1,3,4),false,(873841/1000000)⟩, ⟨areaIndex (0,3,4),false,(323661/500000)⟩,
   ⟨areaIndex (3,5,7),true,(314237/1000000)⟩, ⟨areaIndex (1,5,8),true,(84121/250000)⟩, ⟨areaIndex (1,4,8),true,(75219/250000)⟩,
   ⟨areaIndex (0,1,3),true,(176339/500000)⟩, ⟨areaIndex (1,3,7),true,(136809/1000000)⟩, ⟨areaIndex (5,7,8),true,(128237/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(28719/250000)⟩, ⟨areaIndex (1,5,7),true,(115247/1000000)⟩, ⟨areaIndex (1,4,5),true,(117829/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[2, 459, 0, 489, 6, 480],⟨areaIndex (1,3,8),true,(1203/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[2, 460, 6, 0, 499, 17, 488],⟨areaIndex (0,5,8),true,(47657/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[442, 458, 6, 1, 442],⟨areaIndex (1,5,8),false,(186699/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[0, 11, 476, 13, 15, 21, 22],⟨areaIndex (2,3,7),true,(195933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[406, 7, 469, 0, 17, 483],⟨areaIndex (1,5,7),true,(57627/500000)⟩⟩, .regular ⟨.polynomial 47,[494, 5, 464],⟨areaIndex (0,3,4),true,(348051/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[495, 4, 462],⟨areaIndex (0,3,5),true,(94157/250000)⟩⟩, .regular ⟨.polynomial 50,[2, 480, 15],⟨areaIndex (1,5,8),true,(336491/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[509, 19, 506, 161, 414],⟨areaIndex (1,2,5),true,(127283/1000000)⟩⟩, .regular ⟨.polynomial 6,[0, 12, 488, 474, 411],⟨areaIndex (1,5,7),true,(57629/500000)⟩⟩,
   .regular ⟨.polynomial 7,[486, 499, 483, 4, 15, 500, 459],⟨areaIndex (4,7,8),true,(114877/1000000)⟩⟩, .regular ⟨.polynomial 8,[1, 500, 484, 4, 3, 501, 460],⟨areaIndex (5,7,8),true,(128263/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(128263/1000000)⟩, ⟨areaIndex (4,7,8),true,(114877/1000000)⟩, ⟨areaIndex (1,5,7),true,(57629/500000)⟩,
   ⟨areaIndex (1,2,5),true,(127283/1000000)⟩, ⟨areaIndex (1,5,8),true,(336491/1000000)⟩, ⟨areaIndex (0,3,5),true,(94157/250000)⟩,
   ⟨areaIndex (0,3,4),true,(348051/1000000)⟩, ⟨areaIndex (1,5,7),true,(57627/500000)⟩, ⟨areaIndex (2,3,7),true,(195933/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(186699/250000)⟩, ⟨areaIndex (0,5,8),true,(47657/250000)⟩, ⟨areaIndex (1,3,8),true,(1203/8000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 18,[488, 485, 1],⟨areaIndex (1,4,8),true,(300877/1000000)⟩⟩, .regular ⟨.polynomial 22,[469, 467, 1],⟨areaIndex (3,5,7),true,(314263/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(314263/1000000)⟩, ⟨areaIndex (1,4,8),true,(300877/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(300877/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(153247/500000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(314263/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(114877/1000000)⟩]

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
  have hsub : exported.all (state37.contains) = true := by decide +kernel
  intro e he
  exact hb38 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmmpllStage2
