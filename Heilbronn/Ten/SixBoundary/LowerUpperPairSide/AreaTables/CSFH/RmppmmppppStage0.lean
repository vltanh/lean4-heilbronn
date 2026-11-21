module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmmpppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmppppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((26099/200000),(293471/500000)), ((106957/1000000),(201211/500000)), ((61809/125000),(204899/250000)), ((60691/100000),(907/1000)), ((87079/250000),(732687/1000000)), ((60691/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((503457/1000000),(204899/250000)), ((26099/200000),(143699/250000)), ((26881/200000),(8388/15625)), ((13029/31250),(894501/1000000)), ((407609/500000),(1)), ((78301/200000),(719839/1000000))]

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
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) true, Bracket.fact (5,8,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(107683528751/125000000000)⟩, ⟨areaIndex (2,4,9),false,(152684197221/250000000000)⟩, ⟨areaIndex (2,4,5),false,(76685005881/100000000000)⟩,
   ⟨areaIndex (2,3,5),false,(119251763/125000000)⟩, ⟨areaIndex (2,3,4),false,(159522873/250000000)⟩, ⟨areaIndex (1,5,9),false,(970034819923/1000000000000)⟩,
   ⟨areaIndex (1,3,5),false,(990052999/1000000000)⟩, ⟨areaIndex (1,2,9),false,(512985345121/1000000000000)⟩, ⟨areaIndex (1,2,5),false,(712639/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(712639/1000000)⟩, ⟨areaIndex (1,2,3),false,(646363573/1000000000)⟩, ⟨areaIndex (0,5,9),false,(173901/200000)⟩,
   ⟨areaIndex (0,4,5),false,(127415001987/200000000000)⟩, ⟨areaIndex (0,3,5),false,(173901/200000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,1,4),false,(59626839963/100000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(87079/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(60691/100000)⟩, ⟨areaIndex (1,3,4),true,(59605529/200000000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(47872082481/200000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(89277832077/500000000000)⟩,
   ⟨areaIndex (0,2,4),true,(51085863131/125000000000)⟩, ⟨areaIndex (0,2,3),true,(9151721947/25000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(27690628541/200000000000)⟩, ⟨areaIndex (0,1,3),true,(36290183831/200000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (107683528751/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (152684197221/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (76685005881/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (119251763/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (159522873/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (970034819923/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (990052999/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (512985345121/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (712639/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (712639/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (646363573/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (173901/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (127415001987/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (173901/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (59626839963/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (87079/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (60691/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (59605529/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (47872082481/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (89277832077/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (51085863131/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (9151721947/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (27690628541/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (36290183831/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 4 5 7 8 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 8 1 2 5 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 5 0 4 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 5 1 3 7 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 4 1 2 7 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 4 8 0 1 3 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 5 9 0 2 4 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 7 9 2 3 4 5

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,2,7,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,5,8,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,2,3,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,4,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,3,4,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,4,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,5,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (5,7,8,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def terms26 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[(4,5,7),(5,7,9)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(4,5,9)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 4) (c := 3) (d := 9) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,4,5) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,3,4) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,4,5) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (4,5,7) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (5,7,9) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨5,0,4,7,8⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 2 3 4 5 7 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 2 5 0 3 4 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 2 5 0 3 8 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 4 8 0 2 3 5

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 4 8 2 3 5 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 7 9 0 1 2 4

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (0,4,5,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (2,4,5,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (3,5,7,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def terms52 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation53 : Relation := .fan (0,2,3) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (0,5,9) 8

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 0 4 2 3 5 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (0,2,3,7)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (0,3,5) 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨3,0,5,7,9⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 2 4 5 7 8 9

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 5 8 2 3 4 9

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 7 9 0 1 2 5

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .fan (1,2,3) 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (1,2,7,9)

def clause69 : Clause := [(relation69.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   clause26_holds S hbox hs,
   clause27_holds S hbox hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   clause52_holds S hs,
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 29, 27],⟨areaIndex (5,7,9),false,(675469/1000000)⟩⟩, .regular ⟨.polynomial 1,[58, 49, 55, 52, 16],⟨areaIndex (0,2,5),true,(53629/500000)⟩⟩,
   .regular ⟨.polynomial 2,[59, 30, 0, 43, 16],⟨areaIndex (1,2,5),true,(136119/1000000)⟩⟩, .regular ⟨.polynomial 3,[55, 33, 54, 36, 7],⟨areaIndex (0,2,7),true,(56459/500000)⟩⟩,
   .regular ⟨.polynomial 4,[35, 31, 34, 32, 5],⟨areaIndex (2,5,7),true,(79359/500000)⟩⟩, .regular ⟨.polynomial 5,[39, 29, 37, 31, 9],⟨areaIndex (3,5,9),true,(57351/500000)⟩⟩,
   .regular ⟨.polynomial 6,[57, 27, 54, 36, 8],⟨areaIndex (0,4,7),true,(91263/500000)⟩⟩, .regular ⟨.polynomial 7,[38, 1, 35, 33, 10],⟨areaIndex (4,5,9),true,(109531/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 24, 36, 26, 7],⟨areaIndex (2,5,8),true,(29351/250000)⟩⟩, .regular ⟨.polynomial 9,[41, 1, 37, 33, 10],⟨areaIndex (3,5,9),true,(122357/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[28, 56, 26, 3, 27, 57, 22],⟨areaIndex (7,8,9),true,(20463/200000)⟩⟩, .regular ⟨.polynomial 11,[8, 54, 39, 64, 52, 56, 16],⟨areaIndex (0,2,8),true,(53167/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(53167/500000)⟩, ⟨areaIndex (7,8,9),true,(20463/200000)⟩, ⟨areaIndex (3,5,9),true,(122357/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(29351/250000)⟩, ⟨areaIndex (4,5,9),true,(109531/1000000)⟩, ⟨areaIndex (0,4,7),true,(91263/500000)⟩,
   ⟨areaIndex (3,5,9),true,(57351/500000)⟩, ⟨areaIndex (2,5,7),true,(79359/500000)⟩, ⟨areaIndex (0,2,7),true,(56459/500000)⟩,
   ⟨areaIndex (1,2,5),true,(136119/1000000)⟩, ⟨areaIndex (0,2,5),true,(53629/500000)⟩, ⟨areaIndex (5,7,9),false,(675469/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[59, 40, 31, 10, 58, 3, 14],⟨areaIndex (0,8,9),true,(66909/500000)⟩⟩, .regular ⟨.polynomial 13,[35, 10, 49, 47, 51, 8, 13],⟨areaIndex (1,3,7),true,(427/4000)⟩⟩,
   .regular ⟨.polynomial 14,[56, 38, 41, 54, 50, 49, 21],⟨areaIndex (3,4,7),true,(12147/100000)⟩⟩, .regular ⟨.polynomial 15,[71, 35, 54, 62, 69, 40, 28],⟨areaIndex (1,4,8),true,(23567/250000)⟩⟩,
   .regular ⟨.polynomial 16,[67, 32, 63, 44, 4, 8, 27],⟨areaIndex (2,4,8),true,(26267/200000)⟩⟩, .regular ⟨.polynomial 17,[52, 34, 43, 44, 48, 39, 20],⟨areaIndex (4,7,9),true,(124613/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[14, 62, 45],⟨areaIndex (0,2,9),true,(149459/500000)⟩⟩, .regular ⟨.polynomial 19,[64, 6, 35],⟨areaIndex (0,5,9),true,(159909/500000)⟩⟩,
   .regular ⟨.polynomial 20,[62, 6, 53],⟨areaIndex (1,2,3),true,(1171/4000)⟩⟩, .regular ⟨.polynomial 21,[5, 58, 41],⟨areaIndex (1,4,5),true,(70067/250000)⟩⟩,
   .regular ⟨.polynomial 22,[55, 52, 7],⟨areaIndex (2,3,4),true,(30747/100000)⟩⟩, .regular ⟨.polynomial 23,[53, 50, 5],⟨areaIndex (2,4,9),true,(310613/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(310613/1000000)⟩, ⟨areaIndex (2,3,4),true,(30747/100000)⟩, ⟨areaIndex (1,4,5),true,(70067/250000)⟩,
   ⟨areaIndex (1,2,3),true,(1171/4000)⟩, ⟨areaIndex (0,5,9),true,(159909/500000)⟩, ⟨areaIndex (0,2,9),true,(149459/500000)⟩,
   ⟨areaIndex (4,7,9),true,(124613/1000000)⟩, ⟨areaIndex (2,4,8),true,(26267/200000)⟩, ⟨areaIndex (1,4,8),true,(23567/250000)⟩,
   ⟨areaIndex (3,4,7),true,(12147/100000)⟩, ⟨areaIndex (1,3,7),true,(427/4000)⟩, ⟨areaIndex (0,8,9),true,(66909/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[19, 24, 51],⟨areaIndex (5,7,9),false,(609751/1000000)⟩⟩, .regular ⟨.polynomial 25,[43, 41, 14],⟨areaIndex (5,7,9),true,(57663/200000)⟩⟩,
   .regular ⟨.polynomial 26,[2],⟨areaIndex (2,4,5),false,(689387/1000000)⟩⟩, .regular ⟨.polynomial 27,[55],⟨areaIndex (4,5,9),false,(153/500)⟩⟩,
   .support 28 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [49, 3] ⟨areaIndex (4,5,9),true,(1761/15625)⟩, .regular ⟨.polynomial 29,[8],⟨areaIndex (1,2,5),true,(1171/4000)⟩⟩,
   .regular ⟨.polynomial 30,[78],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 31,[57],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[44, 52, 77, 79, 88, 72, 71],⟨areaIndex (1,3,8),true,(260577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[45, 53, 78, 80, 85, 10, 67],⟨areaIndex (2,3,8),true,(372449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[46, 54, 79, 81, 30, 64, 29],⟨areaIndex (2,7,8),true,(105501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[47, 55, 80, 82, 16, 11, 63],⟨areaIndex (2,8,9),true,(358299/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(358299/1000000)⟩, ⟨areaIndex (2,7,8),true,(105501/1000000)⟩, ⟨areaIndex (2,3,8),true,(372449/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(260577/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (1,2,5),true,(1171/4000)⟩, ⟨areaIndex (4,5,9),true,(1761/15625)⟩, ⟨areaIndex (4,5,9),false,(153/500)⟩,
   ⟨areaIndex (2,4,5),false,(689387/1000000)⟩, ⟨areaIndex (5,7,9),true,(57663/200000)⟩, ⟨areaIndex (5,7,9),false,(609751/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[48, 56, 81, 83, 85, 60, 26],⟨areaIndex (3,8,9),true,(19457/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[48, 53, 24, 82, 87, 63, 61],⟨areaIndex (3,4,8),true,(2043/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[48, 71, 24, 80, 22, 21, 0],⟨areaIndex (4,7,8),true,(101523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[46, 66, 75, 81, 95, 91, 88],⟨areaIndex (0,3,7),true,(7927/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[47, 67, 76, 82, 80, 17, 64],⟨areaIndex (3,4,7),true,(169051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[48, 68, 77, 83, 8, 7, 4],⟨areaIndex (3,7,8),true,(176773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[48, 65, 79, 9, 78, 64, 16],⟨areaIndex (7,8,9),true,(28881/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[47, 2, 73, 76, 13, 82, 21],⟨areaIndex (1,5,7),true,(165591/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[48, 3, 74, 77, 12, 70],⟨areaIndex (3,5,7),false,(629061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[49, 4, 75, 78, 45, 35, 16],⟨areaIndex (5,7,9),false,(18003/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[47, 28, 73, 76, 15, 94, 26],⟨areaIndex (0,5,7),true,(57043/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[48, 29, 74, 77, 20, 19],⟨areaIndex (4,5,7),false,(526031/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(526031/1000000)⟩, ⟨areaIndex (0,5,7),true,(57043/200000)⟩, ⟨areaIndex (5,7,9),false,(18003/31250)⟩,
   ⟨areaIndex (3,5,7),false,(629061/1000000)⟩, ⟨areaIndex (1,5,7),true,(165591/500000)⟩, ⟨areaIndex (7,8,9),true,(28881/200000)⟩,
   ⟨areaIndex (3,7,8),true,(176773/1000000)⟩, ⟨areaIndex (3,4,7),true,(169051/1000000)⟩, ⟨areaIndex (0,3,7),true,(7927/50000)⟩,
   ⟨areaIndex (4,7,8),true,(101523/1000000)⟩, ⟨areaIndex (3,4,8),true,(2043/20000)⟩, ⟨areaIndex (3,8,9),true,(19457/200000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[48, 64, 12, 39, 25, 74, 72],⟨areaIndex (3,4,8),true,(116153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[4, 67, 7, 72, 88, 5],⟨areaIndex (1,5,8),true,(69343/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[2, 68, 11, 70, 98, 3],⟨areaIndex (0,5,8),true,(399/4000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 69, 12, 71, 75, 41, 73],⟨areaIndex (3,8,9),true,(19733/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[6, 9, 68, 70, 47, 80],⟨areaIndex (2,5,8),true,(27531/200000)⟩⟩, .regular ⟨.polynomial 32,[18, 71],⟨areaIndex (2,3,5),true,(705351/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[19, 72],⟨areaIndex (2,5,9),true,(705351/1000000)⟩⟩, .regular ⟨.polynomial 34,[102, 4, 75],⟨areaIndex (0,4,5),true,(1143/4000)⟩⟩,
   .regular ⟨.polynomial 35,[89, 86, 15],⟨areaIndex (2,3,4),true,(355051/1000000)⟩⟩, .regular ⟨.polynomial 36,[40, 4, 77],⟨areaIndex (2,4,5),true,(36199/100000)⟩⟩,
   .regular ⟨.polynomial 37,[78, 19, 76],⟨areaIndex (4,5,7),true,(287523/1000000)⟩⟩, .regular ⟨.polynomial 38,[77, 75, 16],⟨areaIndex (5,7,9),true,(66081/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(66081/200000)⟩, ⟨areaIndex (4,5,7),true,(287523/1000000)⟩, ⟨areaIndex (2,4,5),true,(36199/100000)⟩,
   ⟨areaIndex (2,3,4),true,(355051/1000000)⟩, ⟨areaIndex (0,4,5),true,(1143/4000)⟩, ⟨areaIndex (2,5,9),true,(705351/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(705351/1000000)⟩, ⟨areaIndex (2,5,8),true,(27531/200000)⟩, ⟨areaIndex (3,8,9),true,(19733/200000)⟩,
   ⟨areaIndex (0,5,8),true,(399/4000)⟩, ⟨areaIndex (1,5,8),true,(69343/500000)⟩, ⟨areaIndex (3,4,8),true,(116153/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 4,[2, 87, 90, 5, 61],⟨areaIndex (2,5,7),true,(162529/1000000)⟩⟩, .regular ⟨.polynomial 39,[100, 83, 47, 51, 16],⟨areaIndex (1,3,9),true,(13811/125000)⟩⟩,
   .regular ⟨.polynomial 40,[113, 88, 6, 5, 35],⟨areaIndex (0,3,4),true,(202301/1000000)⟩⟩, .regular ⟨.polynomial 41,[7, 81, 16, 83, 15],⟨areaIndex (0,5,8),true,(6309/62500)⟩⟩,
   .regular ⟨.polynomial 7,[6, 54, 9, 90, 32],⟨areaIndex (4,5,9),true,(121157/1000000)⟩⟩, .regular ⟨.polynomial 42,[11, 81, 12, 55, 65],⟨areaIndex (3,5,8),true,(95697/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 82, 11, 84, 20],⟨areaIndex (2,5,8),true,(140103/1000000)⟩⟩, .regular ⟨.polynomial 9,[99, 2, 12, 91, 68],⟨areaIndex (3,5,9),true,(3933/31250)⟩⟩,
   .regular ⟨.polynomial 43,[9, 100, 8, 11, 3, 101, 36],⟨areaIndex (4,7,9),true,(171243/1000000)⟩⟩, .regular ⟨.polynomial 44,[6, 2, 20, 38, 116, 15, 42],⟨areaIndex (0,3,8),true,(91637/500000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 15, 18, 39, 119, 3, 38],⟨areaIndex (0,8,9),true,(187243/1000000)⟩⟩, .regular ⟨.polynomial 13,[93, 41, 107, 17, 9, 10, 71],⟨areaIndex (1,3,7),true,(25719/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(25719/200000)⟩, ⟨areaIndex (0,8,9),true,(187243/1000000)⟩, ⟨areaIndex (0,3,8),true,(91637/500000)⟩,
   ⟨areaIndex (4,7,9),true,(171243/1000000)⟩, ⟨areaIndex (3,5,9),true,(3933/31250)⟩, ⟨areaIndex (2,5,8),true,(140103/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(95697/1000000)⟩, ⟨areaIndex (4,5,9),true,(121157/1000000)⟩, ⟨areaIndex (0,5,8),true,(6309/62500)⟩,
   ⟨areaIndex (0,3,4),true,(202301/1000000)⟩, ⟨areaIndex (1,3,9),true,(13811/125000)⟩, ⟨areaIndex (2,5,7),true,(162529/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 15,[128, 92, 111, 119, 126, 23, 85],⟨areaIndex (1,4,8),true,(12093/125000)⟩⟩, .regular ⟨.polynomial 46,[125, 93, 19, 120, 42, 24, 86],⟨areaIndex (2,4,8),true,(75933/500000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 0, 19, 25, 106, 94, 42],⟨areaIndex (4,8,9),true,(60469/500000)⟩⟩, .regular ⟨.polynomial 48,[132, 6, 126, 111, 130, 102, 84],⟨areaIndex (0,7,9),true,(93749/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[19, 16, 102, 103, 18, 98, 44],⟨areaIndex (4,7,9),true,(175991/1000000)⟩⟩, .regular ⟨.polynomial 18,[73, 1, 104],⟨areaIndex (0,2,9),true,(299667/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[125, 14, 98],⟨areaIndex (0,4,5),true,(8967/31250)⟩⟩, .regular ⟨.polynomial 19,[15, 8, 95],⟨areaIndex (0,5,9),true,(381187/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[122, 8, 113],⟨areaIndex (1,2,3),true,(62919/200000)⟩⟩, .regular ⟨.polynomial 21,[8, 31, 101],⟨areaIndex (1,4,5),true,(32843/100000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 15, 102],⟨areaIndex (2,4,5),true,(384969/1000000)⟩⟩, .regular ⟨.polynomial 23,[113, 110, 6],⟨areaIndex (2,4,9),true,(361991/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(361991/1000000)⟩, ⟨areaIndex (2,4,5),true,(384969/1000000)⟩, ⟨areaIndex (1,4,5),true,(32843/100000)⟩,
   ⟨areaIndex (1,2,3),true,(62919/200000)⟩, ⟨areaIndex (0,5,9),true,(381187/1000000)⟩, ⟨areaIndex (0,4,5),true,(8967/31250)⟩,
   ⟨areaIndex (0,2,9),true,(299667/1000000)⟩, ⟨areaIndex (4,7,9),true,(175991/1000000)⟩, ⟨areaIndex (0,7,9),true,(93749/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(60469/500000)⟩, ⟨areaIndex (2,4,8),true,(75933/500000)⟩, ⟨areaIndex (1,4,8),true,(12093/125000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 51,[18, 42, 102],⟨areaIndex (3,5,7),true,(36547/100000)⟩⟩, .regular ⟨.polynomial 26,[1],⟨areaIndex (2,4,5),false,(638009/1000000)⟩⟩,
   .support 28 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [27, 40] ⟨areaIndex (4,5,9),true,(62803/500000)⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (1,2,5),true,(62919/200000)⟩⟩,
   .regular ⟨.polynomial 30,[9],⟨areaIndex (0,2,5),true,(8967/31250)⟩⟩, .regular ⟨.polynomial 52,[6],⟨areaIndex (2,3,4),false,(615031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[102, 110, 26, 137, 146, 130, 129],⟨areaIndex (1,3,8),true,(26203/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[103, 111, 27, 138, 87, 121, 30],⟨areaIndex (2,7,8),true,(106057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[104, 112, 28, 139, 14, 8, 37],⟨areaIndex (2,8,9),true,(368763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[105, 113, 29, 140, 53, 52, 8],⟨areaIndex (3,7,8),true,(190413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[101, 121, 130, 136, 134, 37, 118],⟨areaIndex (3,4,7),true,(177677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[102, 122, 131, 137, 22, 21, 20],⟨areaIndex (4,7,8),true,(111123/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(111123/1000000)⟩, ⟨areaIndex (3,4,7),true,(177677/1000000)⟩, ⟨areaIndex (3,7,8),true,(190413/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(368763/1000000)⟩, ⟨areaIndex (2,7,8),true,(106057/1000000)⟩, ⟨areaIndex (1,3,8),true,(26203/100000)⟩,
   ⟨areaIndex (2,3,4),false,(615031/1000000)⟩, ⟨areaIndex (0,2,5),true,(8967/31250)⟩, ⟨areaIndex (1,2,5),true,(62919/200000)⟩,
   ⟨areaIndex (4,5,9),true,(62803/500000)⟩, ⟨areaIndex (2,4,5),false,(638009/1000000)⟩, ⟨areaIndex (3,5,7),true,(36547/100000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[102, 30, 46, 5, 132, 118, 36],⟨areaIndex (7,8,9),true,(19479/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 2, 127, 130, 149, 148],⟨areaIndex (0,2,7),true,(3661/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 3, 128, 131, 10, 137, 16],⟨areaIndex (1,5,7),true,(45111/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 4, 129, 132, 67, 125],⟨areaIndex (3,5,7),false,(618639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[10, 5, 130, 133, 100, 32, 13],⟨areaIndex (5,7,9),false,(140729/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[102, 24, 128, 131, 12, 22, 21],⟨areaIndex (0,5,7),true,(150647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[103, 25, 129, 132, 19, 47],⟨areaIndex (2,5,7),true,(41507/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[103, 43, 130, 0, 46, 129, 127],⟨areaIndex (3,4,7),true,(96753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[104, 120, 11, 37, 47, 130, 128],⟨areaIndex (3,4,8),true,(121289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[105, 121, 12, 38, 51, 37],⟨areaIndex (3,5,8),true,(48307/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 124, 12, 0, 145, 7],⟨areaIndex (1,5,8),true,(147597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[6, 10, 123, 125, 5, 27],⟨areaIndex (0,5,8),true,(112753/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(112753/1000000)⟩, ⟨areaIndex (1,5,8),true,(147597/1000000)⟩, ⟨areaIndex (3,5,8),true,(48307/500000)⟩,
   ⟨areaIndex (3,4,8),true,(121289/1000000)⟩, ⟨areaIndex (3,4,7),true,(96753/500000)⟩, ⟨areaIndex (2,5,7),true,(41507/250000)⟩,
   ⟨areaIndex (0,5,7),true,(150647/500000)⟩, ⟨areaIndex (5,7,9),false,(140729/250000)⟩, ⟨areaIndex (3,5,7),false,(618639/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(45111/125000)⟩, ⟨areaIndex (0,2,7),true,(3661/31250)⟩, ⟨areaIndex (7,8,9),true,(19479/125000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[7, 11, 124, 126, 22, 138, 24],⟨areaIndex (2,4,8),false,(88007/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[8, 12, 125, 127, 6, 54],⟨areaIndex (2,5,8),true,(143961/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[18, 128],⟨areaIndex (2,3,5),true,(705907/1000000)⟩⟩, .regular ⟨.polynomial 33,[19, 129],⟨areaIndex (2,5,9),true,(705907/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[14, 72, 145],⟨areaIndex (0,2,3),true,(92173/250000)⟩⟩, .regular ⟨.polynomial 34,[160, 5, 133],⟨areaIndex (0,4,5),true,(298753/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[6, 43, 130],⟨areaIndex (0,5,9),true,(98249/250000)⟩⟩, .regular ⟨.polynomial 35,[148, 145, 11],⟨areaIndex (2,3,4),true,(189753/500000)⟩⟩,
   .regular ⟨.polynomial 36,[42, 6, 136],⟨areaIndex (2,4,5),true,(388827/1000000)⟩⟩, .regular ⟨.polynomial 37,[137, 21, 135],⟨areaIndex (4,5,7),true,(297123/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[136, 134, 21],⟨areaIndex (5,7,9),true,(42729/125000)⟩⟩, .regular ⟨.polynomial 3,[6, 149, 170, 152, 29],⟨areaIndex (0,2,7),true,(29387/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(29387/250000)⟩, ⟨areaIndex (5,7,9),true,(42729/125000)⟩, ⟨areaIndex (4,5,7),true,(297123/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(388827/1000000)⟩, ⟨areaIndex (2,3,4),true,(189753/500000)⟩, ⟨areaIndex (0,5,9),true,(98249/250000)⟩,
   ⟨areaIndex (0,4,5),true,(298753/1000000)⟩, ⟨areaIndex (0,2,3),true,(92173/250000)⟩, ⟨areaIndex (2,5,9),true,(705907/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(705907/1000000)⟩, ⟨areaIndex (2,5,8),true,(143961/1000000)⟩, ⟨areaIndex (2,4,8),false,(88007/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 4,[3, 147, 150, 8, 121],⟨areaIndex (2,5,7),true,(1667/10000)⟩⟩, .regular ⟨.polynomial 39,[160, 143, 49, 53, 21],⟨areaIndex (1,3,9),true,(58699/500000)⟩⟩,
   .regular ⟨.polynomial 55,[173, 17, 169, 6, 13],⟨areaIndex (0,3,4),true,(241069/1000000)⟩⟩, .regular ⟨.polynomial 56,[21, 139, 8, 141, 22],⟨areaIndex (0,5,8),true,(7169/62500)⟩⟩,
   .regular ⟨.polynomial 7,[7, 56, 12, 150, 92],⟨areaIndex (4,5,9),true,(63167/500000)⟩⟩, .regular ⟨.polynomial 42,[14, 141, 15, 57, 125],⟨areaIndex (3,5,8),true,(48619/500000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 142, 14, 144, 25],⟨areaIndex (2,5,8),true,(36041/250000)⟩⟩, .regular ⟨.polynomial 9,[159, 2, 15, 151, 128],⟨areaIndex (3,5,9),true,(126729/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[0, 179, 16, 5, 160, 14, 96],⟨areaIndex (0,4,9),true,(275357/1000000)⟩⟩, .regular ⟨.polynomial 43,[11, 161, 10, 13, 4, 162, 97],⟨areaIndex (4,7,9),true,(11653/62500)⟩⟩,
   .regular ⟨.polynomial 44,[7, 3, 25, 41, 177, 19, 44],⟨areaIndex (0,3,8),true,(105959/500000)⟩⟩, .regular ⟨.polynomial 12,[178, 19, 56, 42, 2, 4, 45],⟨areaIndex (0,8,9),true,(54877/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(54877/250000)⟩, ⟨areaIndex (0,3,8),true,(105959/500000)⟩, ⟨areaIndex (4,7,9),true,(11653/62500)⟩,
   ⟨areaIndex (0,4,9),true,(275357/1000000)⟩, ⟨areaIndex (3,5,9),true,(126729/1000000)⟩, ⟨areaIndex (2,5,8),true,(36041/250000)⟩,
   ⟨areaIndex (3,5,8),true,(48619/500000)⟩, ⟨areaIndex (4,5,9),true,(63167/500000)⟩, ⟨areaIndex (0,5,8),true,(7169/62500)⟩,
   ⟨areaIndex (0,3,4),true,(241069/1000000)⟩, ⟨areaIndex (1,3,9),true,(58699/500000)⟩, ⟨areaIndex (2,5,7),true,(1667/10000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 13,[154, 44, 168, 21, 10, 11, 132],⟨areaIndex (1,3,7),true,(26577/200000)⟩⟩, .regular ⟨.polynomial 15,[189, 153, 172, 180, 187, 28, 146],⟨areaIndex (1,4,8),true,(97293/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[21, 154, 23, 181, 45, 29, 147],⟨areaIndex (2,4,8),true,(77481/500000)⟩⟩, .regular ⟨.polynomial 47,[7, 0, 23, 30, 167, 155, 103],⟨areaIndex (4,8,9),true,(25117/200000)⟩⟩,
   .regular ⟨.polynomial 48,[193, 6, 187, 172, 191, 163, 145],⟨areaIndex (0,7,9),true,(95733/1000000)⟩⟩, .regular ⟨.polynomial 17,[21, 18, 163, 164, 20, 159, 105],⟨areaIndex (4,7,9),true,(192433/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[18, 98, 171],⟨areaIndex (0,2,3),true,(5767/15625)⟩⟩, .regular ⟨.polynomial 18,[19, 2, 166],⟨areaIndex (0,2,9),true,(306281/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[187, 16, 160],⟨areaIndex (0,4,5),true,(9397/31250)⟩⟩, .regular ⟨.polynomial 19,[17, 9, 157],⟨areaIndex (0,5,9),true,(106803/250000)⟩⟩,
   .regular ⟨.polynomial 20,[184, 9, 175],⟨areaIndex (1,2,3),true,(63777/200000)⟩⟩, .regular ⟨.polynomial 21,[9, 36, 163],⟨areaIndex (1,4,5),true,(33789/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(33789/100000)⟩, ⟨areaIndex (1,2,3),true,(63777/200000)⟩, ⟨areaIndex (0,5,9),true,(106803/250000)⟩,
   ⟨areaIndex (0,4,5),true,(9397/31250)⟩, ⟨areaIndex (0,2,9),true,(306281/1000000)⟩, ⟨areaIndex (0,2,3),true,(5767/15625)⟩,
   ⟨areaIndex (4,7,9),true,(192433/1000000)⟩, ⟨areaIndex (0,7,9),true,(95733/1000000)⟩, ⟨areaIndex (4,8,9),true,(25117/200000)⟩,
   ⟨areaIndex (2,4,8),true,(77481/500000)⟩, ⟨areaIndex (1,4,8),true,(97293/1000000)⟩, ⟨areaIndex (1,3,7),true,(26577/200000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 50,[9, 17, 164],⟨areaIndex (2,4,5),true,(196063/500000)⟩⟩, .regular ⟨.polynomial 23,[175, 172, 7],⟨areaIndex (2,4,9),true,(378433/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[20, 52, 164],⟨areaIndex (3,5,7),true,(380651/1000000)⟩⟩, .regular ⟨.polynomial 26,[2],⟨areaIndex (2,4,9),false,(303937/500000)⟩⟩,
   .support 28 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [30, 47] ⟨areaIndex (4,5,9),true,(33407/250000)⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (1,2,5),true,(63777/200000)⟩⟩,
   .regular ⟨.polynomial 30,[9],⟨areaIndex (0,2,5),true,(9397/31250)⟩⟩, .regular ⟨.polynomial 52,[35],⟨areaIndex (2,4,5),false,(310247/500000)⟩⟩,
   .regular ⟨.polynomial 52,[7],⟨areaIndex (2,3,4),false,(303937/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[165, 173, 29, 200, 209, 193, 192],⟨areaIndex (1,3,8),true,(66137/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[166, 174, 30, 201, 34, 184, 33],⟨areaIndex (2,7,8),true,(53671/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[167, 175, 31, 202, 15, 9, 43],⟨areaIndex (2,8,9),true,(377609/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(377609/1000000)⟩, ⟨areaIndex (2,7,8),true,(53671/500000)⟩, ⟨areaIndex (1,3,8),true,(66137/250000)⟩,
   ⟨areaIndex (2,3,4),false,(303937/500000)⟩, ⟨areaIndex (2,4,5),false,(310247/500000)⟩, ⟨areaIndex (0,2,5),true,(9397/31250)⟩,
   ⟨areaIndex (1,2,5),true,(63777/200000)⟩, ⟨areaIndex (4,5,9),true,(33407/250000)⟩, ⟨areaIndex (2,4,9),false,(303937/500000)⟩,
   ⟨areaIndex (3,5,7),true,(380651/1000000)⟩, ⟨areaIndex (2,4,9),true,(378433/1000000)⟩, ⟨areaIndex (2,4,5),true,(196063/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[168, 176, 32, 203, 116, 52, 9],⟨areaIndex (3,7,8),true,(197259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[164, 184, 193, 199, 213, 18, 206],⟨areaIndex (0,3,7),true,(159087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[165, 185, 194, 200, 24, 23, 22],⟨areaIndex (4,7,8),true,(112877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[165, 33, 52, 5, 195, 181, 40],⟨areaIndex (7,8,9),true,(159489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 56, 190, 193, 21, 211],⟨areaIndex (0,2,7),true,(118993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 57, 191, 194, 11, 200, 17],⟨areaIndex (1,5,7),true,(182929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[9, 58, 192, 195, 51, 17],⟨areaIndex (2,5,7),true,(16799/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 59, 193, 196, 131, 189],⟨areaIndex (3,5,7),false,(153811/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[11, 60, 194, 197, 164, 36, 15],⟨areaIndex (5,7,9),false,(13951/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[17, 27, 192, 195, 14, 24, 23],⟨areaIndex (0,5,7),true,(160029/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[166, 47, 193, 3, 50, 192, 190],⟨areaIndex (3,4,7),true,(103343/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[167, 183, 11, 40, 51, 193, 191],⟨areaIndex (3,4,8),true,(123929/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(123929/1000000)⟩, ⟨areaIndex (3,4,7),true,(103343/500000)⟩, ⟨areaIndex (0,5,7),true,(160029/500000)⟩,
   ⟨areaIndex (5,7,9),false,(13951/25000)⟩, ⟨areaIndex (3,5,7),false,(153811/250000)⟩, ⟨areaIndex (2,5,7),true,(16799/100000)⟩,
   ⟨areaIndex (1,5,7),true,(182929/500000)⟩, ⟨areaIndex (0,2,7),true,(118993/1000000)⟩, ⟨areaIndex (7,8,9),true,(159489/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(112877/1000000)⟩, ⟨areaIndex (0,3,7),true,(159087/1000000)⟩, ⟨areaIndex (3,7,8),true,(197259/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[168, 184, 12, 41, 57, 40],⟨areaIndex (3,5,8),true,(48707/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 187, 12, 0, 208, 7],⟨areaIndex (1,5,8),true,(149667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[5, 10, 186, 188, 4, 28],⟨areaIndex (0,5,8),true,(15567/125000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[6, 11, 187, 189, 19, 201, 25],⟨areaIndex (2,4,8),false,(335111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[7, 12, 188, 190, 9, 60],⟨areaIndex (2,5,8),true,(145639/1000000)⟩⟩, .regular ⟨.polynomial 32,[18, 191],⟨areaIndex (2,3,5),true,(88399/125000)⟩⟩,
   .regular ⟨.polynomial 33,[19, 192],⟨areaIndex (2,5,9),true,(88399/125000)⟩⟩, .regular ⟨.polynomial 53,[14, 17, 208],⟨areaIndex (0,2,3),true,(9277/25000)⟩⟩,
   .regular ⟨.polynomial 59,[45, 5, 7],⟨areaIndex (0,3,5),true,(108467/250000)⟩⟩, .regular ⟨.polynomial 34,[224, 6, 197],⟨areaIndex (0,4,5),true,(38817/125000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 46, 194],⟨areaIndex (0,5,9),true,(109261/250000)⟩⟩, .regular ⟨.polynomial 35,[212, 209, 12],⟨areaIndex (2,3,4),true,(196343/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(196343/500000)⟩, ⟨areaIndex (0,5,9),true,(109261/250000)⟩, ⟨areaIndex (0,4,5),true,(38817/125000)⟩,
   ⟨areaIndex (0,3,5),true,(108467/250000)⟩, ⟨areaIndex (0,2,3),true,(9277/25000)⟩, ⟨areaIndex (2,5,9),true,(88399/125000)⟩,
   ⟨areaIndex (2,3,5),true,(88399/125000)⟩, ⟨areaIndex (2,5,8),true,(145639/1000000)⟩, ⟨areaIndex (2,4,8),false,(335111/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(15567/125000)⟩, ⟨areaIndex (1,5,8),true,(149667/1000000)⟩, ⟨areaIndex (3,5,8),true,(48707/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 36,[45, 7, 200],⟨areaIndex (2,4,5),true,(393601/1000000)⟩⟩, .regular ⟨.polynomial 37,[201, 22, 199],⟨areaIndex (4,5,7),true,(298877/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[200, 198, 22],⟨areaIndex (5,7,9),true,(345489/1000000)⟩⟩, .regular ⟨.polynomial 3,[7, 213, 234, 216, 30],⟨areaIndex (0,2,7),true,(59649/500000)⟩⟩,
   .regular ⟨.polynomial 60,[10, 214, 217, 3, 31],⟨areaIndex (2,5,7),true,(42103/250000)⟩⟩, .regular ⟨.polynomial 61,[8, 207, 27, 57, 21],⟨areaIndex (0,3,9),true,(6147/62500)⟩⟩,
   .regular ⟨.polynomial 39,[225, 208, 53, 58, 22],⟨areaIndex (1,3,9),true,(14889/125000)⟩⟩, .regular ⟨.polynomial 55,[238, 19, 234, 7, 15],⟨areaIndex (0,3,4),true,(65029/250000)⟩⟩,
   .regular ⟨.polynomial 56,[22, 204, 9, 206, 23],⟨areaIndex (0,5,8),true,(63087/500000)⟩⟩, .regular ⟨.polynomial 42,[15, 205, 16, 61, 189],⟨areaIndex (3,5,8),true,(97769/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 206, 15, 208, 25],⟨areaIndex (2,5,8),true,(145923/1000000)⟩⟩, .regular ⟨.polynomial 9,[223, 42, 16, 215, 43],⟨areaIndex (3,5,9),true,(64319/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(64319/500000)⟩, ⟨areaIndex (2,5,8),true,(145923/1000000)⟩, ⟨areaIndex (3,5,8),true,(97769/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(63087/500000)⟩, ⟨areaIndex (0,3,4),true,(65029/250000)⟩, ⟨areaIndex (1,3,9),true,(14889/125000)⟩,
   ⟨areaIndex (0,3,9),true,(6147/62500)⟩, ⟨areaIndex (2,5,7),true,(42103/250000)⟩, ⟨areaIndex (0,2,7),true,(59649/500000)⟩,
   ⟨areaIndex (5,7,9),true,(345489/1000000)⟩, ⟨areaIndex (4,5,7),true,(298877/1000000)⟩, ⟨areaIndex (2,4,5),true,(393601/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 57,[0, 243, 17, 4, 224, 14, 160],⟨areaIndex (0,4,9),true,(292617/1000000)⟩⟩, .regular ⟨.polynomial 43,[11, 225, 10, 13, 44, 226, 161],⟨areaIndex (4,7,9),true,(96963/500000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 3, 26, 43, 241, 20, 42],⟨areaIndex (0,3,8),true,(28403/125000)⟩⟩, .regular ⟨.polynomial 12,[242, 20, 59, 44, 2, 4, 43],⟨areaIndex (0,8,9),true,(23567/100000)⟩⟩,
   .regular ⟨.polynomial 13,[218, 46, 232, 22, 9, 11, 196],⟨areaIndex (1,3,7),true,(16757/125000)⟩⟩, .regular ⟨.polynomial 15,[253, 217, 236, 244, 251, 29, 210],⟨areaIndex (1,4,8),true,(12197/125000)⟩⟩,
   .regular ⟨.polynomial 46,[22, 218, 24, 245, 47, 30, 211],⟨areaIndex (2,4,8),true,(158187/1000000)⟩⟩, .regular ⟨.polynomial 47,[7, 0, 24, 31, 231, 219, 167],⟨areaIndex (4,8,9),true,(128599/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[257, 6, 251, 236, 255, 227, 209],⟨areaIndex (0,7,9),true,(96709/1000000)⟩⟩, .regular ⟨.polynomial 17,[21, 18, 227, 228, 20, 223, 169],⟨areaIndex (4,7,9),true,(199473/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[18, 44, 235],⟨areaIndex (0,2,3),true,(74277/200000)⟩⟩, .regular ⟨.polynomial 18,[19, 2, 230],⟨areaIndex (0,2,9),true,(309007/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(309007/1000000)⟩, ⟨areaIndex (0,2,3),true,(74277/200000)⟩, ⟨areaIndex (4,7,9),true,(199473/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(96709/1000000)⟩, ⟨areaIndex (4,8,9),true,(128599/1000000)⟩, ⟨areaIndex (2,4,8),true,(158187/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(12197/125000)⟩, ⟨areaIndex (1,3,7),true,(16757/125000)⟩, ⟨areaIndex (0,8,9),true,(23567/100000)⟩,
   ⟨areaIndex (0,3,8),true,(28403/125000)⟩, ⟨areaIndex (4,7,9),true,(96963/500000)⟩, ⟨areaIndex (0,4,9),true,(292617/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 49,[251, 15, 224],⟨areaIndex (0,4,5),true,(156087/500000)⟩⟩, .regular ⟨.polynomial 19,[16, 9, 221],⟨areaIndex (0,5,9),true,(113711/250000)⟩⟩,
   .regular ⟨.polynomial 20,[248, 9, 239],⟨areaIndex (1,2,3),true,(40007/125000)⟩⟩, .regular ⟨.polynomial 21,[9, 37, 227],⟨areaIndex (1,4,5),true,(340243/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[9, 17, 228],⟨areaIndex (2,4,5),true,(39711/100000)⟩⟩, .regular ⟨.polynomial 23,[239, 236, 7],⟨areaIndex (2,4,9),true,(385473/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[20, 53, 228],⟨areaIndex (3,5,7),true,(97007/250000)⟩⟩, .regular ⟨.polynomial 26,[2],⟨areaIndex (2,4,9),false,(60289/100000)⟩⟩,
   .support 28 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [30, 47] ⟨areaIndex (4,5,9),true,(135841/1000000)⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (1,2,5),true,(40007/125000)⟩⟩,
   .regular ⟨.polynomial 30,[9],⟨areaIndex (0,2,5),true,(156087/500000)⟩⟩, .regular ⟨.polynomial 52,[35],⟨areaIndex (2,4,5),false,(303657/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(303657/500000)⟩, ⟨areaIndex (0,2,5),true,(156087/500000)⟩, ⟨areaIndex (1,2,5),true,(40007/125000)⟩,
   ⟨areaIndex (4,5,9),true,(135841/1000000)⟩, ⟨areaIndex (2,4,9),false,(60289/100000)⟩, ⟨areaIndex (3,5,7),true,(97007/250000)⟩,
   ⟨areaIndex (2,4,9),true,(385473/1000000)⟩, ⟨areaIndex (2,4,5),true,(39711/100000)⟩, ⟨areaIndex (1,4,5),true,(340243/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(40007/125000)⟩, ⟨areaIndex (0,5,9),true,(113711/250000)⟩, ⟨areaIndex (0,4,5),true,(156087/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 52,[7],⟨areaIndex (2,3,4),false,(60289/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[229, 237, 28, 264, 273, 257, 256],⟨areaIndex (1,3,8),true,(266647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[230, 238, 29, 265, 34, 248, 33],⟨areaIndex (2,7,8),true,(107847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[231, 239, 30, 266, 15, 9, 44],⟨areaIndex (2,8,9),true,(191139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[232, 240, 31, 267, 62, 53, 9],⟨areaIndex (3,7,8),true,(100967/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[228, 248, 257, 263, 277, 18, 35],⟨areaIndex (0,3,7),true,(32583/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[229, 249, 258, 264, 24, 23, 22],⟨areaIndex (4,7,8),true,(28547/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[229, 33, 53, 5, 259, 245, 40],⟨areaIndex (7,8,9),true,(161001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 57, 254, 257, 21, 275],⟨areaIndex (0,2,7),true,(120331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 58, 255, 258, 11, 264, 17],⟨areaIndex (1,5,7),true,(367419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[9, 59, 256, 259, 52, 17],⟨areaIndex (2,5,7),true,(85173/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 60, 257, 260, 195, 253],⟨areaIndex (3,5,7),false,(19151/31250)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(19151/31250)⟩, ⟨areaIndex (2,5,7),true,(85173/500000)⟩, ⟨areaIndex (1,5,7),true,(367419/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(120331/1000000)⟩, ⟨areaIndex (7,8,9),true,(161001/1000000)⟩, ⟨areaIndex (4,7,8),true,(28547/250000)⟩,
   ⟨areaIndex (0,3,7),true,(32583/200000)⟩, ⟨areaIndex (3,7,8),true,(100967/500000)⟩, ⟨areaIndex (2,8,9),true,(191139/500000)⟩,
   ⟨areaIndex (2,7,8),true,(107847/1000000)⟩, ⟨areaIndex (1,3,8),true,(266647/1000000)⟩, ⟨areaIndex (2,3,4),false,(60289/100000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[11, 61, 258, 261, 228, 36, 15],⟨areaIndex (5,7,9),false,(34681/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[17, 27, 256, 259, 14, 24, 23],⟨areaIndex (0,5,7),true,(334181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[230, 47, 257, 3, 50, 256, 254],⟨areaIndex (3,4,7),true,(53297/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[231, 247, 11, 40, 51, 257, 255],⟨areaIndex (3,4,8),true,(15669/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[232, 248, 12, 41, 58, 40],⟨areaIndex (3,5,8),true,(49067/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[4, 9, 249, 251, 3, 27],⟨areaIndex (0,5,8),true,(132239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[5, 10, 250, 252, 18, 264, 24],⟨areaIndex (2,4,8),false,(323553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[6, 11, 251, 253, 8, 60],⟨areaIndex (2,5,8),true,(73537/500000)⟩⟩,
   .regular ⟨.polynomial 32,[17, 254],⟨areaIndex (2,3,5),true,(707697/1000000)⟩⟩, .regular ⟨.polynomial 33,[18, 255],⟨areaIndex (2,5,9),true,(707697/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[13, 16, 271],⟨areaIndex (0,2,3),true,(188123/500000)⟩⟩, .regular ⟨.polynomial 59,[44, 5, 6],⟨areaIndex (0,3,5),true,(457597/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(457597/1000000)⟩, ⟨areaIndex (0,2,3),true,(188123/500000)⟩, ⟨areaIndex (2,5,9),true,(707697/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(707697/1000000)⟩, ⟨areaIndex (2,5,8),true,(73537/500000)⟩, ⟨areaIndex (2,4,8),false,(323553/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(132239/1000000)⟩, ⟨areaIndex (3,5,8),true,(49067/500000)⟩, ⟨areaIndex (3,4,8),true,(15669/125000)⟩,
   ⟨areaIndex (3,4,7),true,(53297/250000)⟩, ⟨areaIndex (0,5,7),true,(334181/1000000)⟩, ⟨areaIndex (5,7,9),false,(34681/62500)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 34,[287, 6, 260],⟨areaIndex (0,4,5),true,(318239/1000000)⟩⟩, .regular ⟨.polynomial 54,[7, 45, 257],⟨areaIndex (0,5,9),true,(460909/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[275, 272, 11],⟨areaIndex (2,3,4),true,(99797/250000)⟩⟩, .regular ⟨.polynomial 36,[44, 7, 263],⟨areaIndex (2,4,5),true,(398261/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[264, 21, 262],⟨areaIndex (4,5,7),true,(75047/250000)⟩⟩, .regular ⟨.polynomial 38,[263, 261, 21],⟨areaIndex (5,7,9),true,(347001/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 276, 297, 279, 29],⟨areaIndex (0,2,7),true,(121081/1000000)⟩⟩, .regular ⟨.polynomial 60,[10, 277, 280, 3, 30],⟨areaIndex (2,5,7),true,(170601/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[8, 270, 26, 56, 20],⟨areaIndex (0,3,9),true,(103639/1000000)⟩⟩, .regular ⟨.polynomial 39,[288, 271, 52, 57, 21],⟨areaIndex (1,3,9),true,(1503/12500)⟩⟩,
   .regular ⟨.polynomial 55,[301, 18, 297, 7, 15],⟨areaIndex (0,3,4),true,(136537/500000)⟩⟩, .regular ⟨.polynomial 56,[21, 267, 9, 269, 22],⟨areaIndex (0,5,8),true,(16657/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(16657/125000)⟩, ⟨areaIndex (0,3,4),true,(136537/500000)⟩, ⟨areaIndex (1,3,9),true,(1503/12500)⟩,
   ⟨areaIndex (0,3,9),true,(103639/1000000)⟩, ⟨areaIndex (2,5,7),true,(170601/1000000)⟩, ⟨areaIndex (0,2,7),true,(121081/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(347001/1000000)⟩, ⟨areaIndex (4,5,7),true,(75047/250000)⟩, ⟨areaIndex (2,4,5),true,(398261/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(99797/250000)⟩, ⟨areaIndex (0,5,9),true,(460909/1000000)⟩, ⟨areaIndex (0,4,5),true,(318239/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 8,[4, 268, 14, 270, 23],⟨areaIndex (2,5,8),true,(147201/1000000)⟩⟩, .regular ⟨.polynomial 62,[56, 5, 27, 286, 25],⟨areaIndex (1,2,7),true,(23269/250000)⟩⟩,
   .regular ⟨.polynomial 9,[286, 41, 16, 278, 42],⟨areaIndex (3,5,9),true,(130121/1000000)⟩⟩, .regular ⟨.polynomial 57,[0, 306, 17, 4, 287, 14, 223],⟨areaIndex (0,4,9),true,(304331/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[274, 46, 272, 286, 10, 57, 40],⟨areaIndex (7,8,9),true,(163653/1000000)⟩⟩, .regular ⟨.polynomial 44,[6, 4, 25, 42, 304, 20, 41],⟨areaIndex (0,3,8),true,(238993/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[305, 20, 58, 43, 2, 5, 42],⟨areaIndex (0,8,9),true,(124119/500000)⟩⟩, .regular ⟨.polynomial 13,[281, 45, 295, 22, 9, 11, 259],⟨areaIndex (1,3,7),true,(134763/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[316, 280, 299, 307, 314, 28, 273],⟨areaIndex (1,4,8),true,(1527/15625)⟩⟩, .regular ⟨.polynomial 46,[22, 281, 24, 308, 46, 29, 274],⟨areaIndex (2,4,8),true,(8047/50000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 0, 24, 30, 294, 282, 230],⟨areaIndex (4,8,9),true,(2038/15625)⟩⟩, .regular ⟨.polynomial 64,[20, 279, 287, 10, 295, 283, 51],⟨areaIndex (3,5,8),true,(9863/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(9863/100000)⟩, ⟨areaIndex (4,8,9),true,(2038/15625)⟩, ⟨areaIndex (2,4,8),true,(8047/50000)⟩,
   ⟨areaIndex (1,4,8),true,(1527/15625)⟩, ⟨areaIndex (1,3,7),true,(134763/1000000)⟩, ⟨areaIndex (0,8,9),true,(124119/500000)⟩,
   ⟨areaIndex (0,3,8),true,(238993/1000000)⟩, ⟨areaIndex (7,8,9),true,(163653/1000000)⟩, ⟨areaIndex (0,4,9),true,(304331/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(130121/1000000)⟩, ⟨areaIndex (1,2,7),true,(23269/250000)⟩, ⟨areaIndex (2,5,8),true,(147201/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 65,[321, 18, 49, 300, 318, 291, 272],⟨areaIndex (0,7,9),true,(98159/1000000)⟩⟩, .regular ⟨.polynomial 17,[22, 19, 291, 292, 21, 287, 233],⟨areaIndex (4,7,9),true,(203093/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[19, 44, 299],⟨areaIndex (0,2,3),true,(94249/250000)⟩⟩, .regular ⟨.polynomial 18,[20, 2, 294],⟨areaIndex (0,2,9),true,(3903/12500)⟩⟩,
   .regular ⟨.polynomial 49,[315, 16, 288],⟨areaIndex (0,4,5),true,(39907/125000)⟩⟩, .regular ⟨.polynomial 19,[17, 10, 285],⟨areaIndex (0,5,9),true,(237247/500000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 10, 303],⟨areaIndex (1,2,3),true,(320839/1000000)⟩⟩, .regular ⟨.polynomial 50,[9, 18, 291],⟨areaIndex (2,4,5),true,(401141/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[302, 299, 6],⟨areaIndex (2,4,9),true,(389093/1000000)⟩⟩, .regular ⟨.polynomial 51,[9, 52, 291],⟨areaIndex (3,5,7),true,(98391/250000)⟩⟩,
   .regular ⟨.polynomial 25,[292, 290, 17],⟨areaIndex (5,7,9),true,(349653/1000000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (2,4,9),false,(598859/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(598859/1000000)⟩, ⟨areaIndex (5,7,9),true,(349653/1000000)⟩, ⟨areaIndex (3,5,7),true,(98391/250000)⟩,
   ⟨areaIndex (2,4,9),true,(389093/1000000)⟩, ⟨areaIndex (2,4,5),true,(401141/1000000)⟩, ⟨areaIndex (1,2,3),true,(320839/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(237247/500000)⟩, ⟨areaIndex (0,4,5),true,(39907/125000)⟩, ⟨areaIndex (0,2,9),true,(3903/12500)⟩,
   ⟨areaIndex (0,2,3),true,(94249/250000)⟩, ⟨areaIndex (4,7,9),true,(203093/1000000)⟩, ⟨areaIndex (0,7,9),true,(98159/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.support 28 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [31, 47] ⟨areaIndex (4,5,9),true,(137359/1000000)⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (1,2,5),true,(320839/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[9],⟨areaIndex (0,2,5),true,(39907/125000)⟩⟩, .regular ⟨.polynomial 52,[36],⟨areaIndex (2,4,5),false,(150203/250000)⟩⟩,
   .regular ⟨.polynomial 52,[8],⟨areaIndex (2,3,4),false,(598859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[294, 17, 29, 23, 16, 303, 6],⟨areaIndex (7,8,9),true,(164129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[294, 302, 30, 329, 35, 312, 34],⟨areaIndex (2,7,8),true,(108427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[295, 303, 31, 330, 15, 10, 45],⟨areaIndex (2,8,9),true,(386043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[296, 304, 32, 331, 62, 53, 10],⟨areaIndex (3,7,8),true,(2071/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[292, 312, 321, 31, 341, 18, 36],⟨areaIndex (0,3,7),true,(167303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[293, 313, 322, 32, 25, 24, 23],⟨areaIndex (4,7,8),true,(115121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[6, 56, 317, 320, 20, 338],⟨areaIndex (0,2,7),true,(30503/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(30503/250000)⟩, ⟨areaIndex (4,7,8),true,(115121/1000000)⟩, ⟨areaIndex (0,3,7),true,(167303/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(2071/10000)⟩, ⟨areaIndex (2,8,9),true,(386043/1000000)⟩, ⟨areaIndex (2,7,8),true,(108427/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(164129/1000000)⟩, ⟨areaIndex (2,3,4),false,(598859/1000000)⟩, ⟨areaIndex (2,4,5),false,(150203/250000)⟩,
   ⟨areaIndex (0,2,5),true,(39907/125000)⟩, ⟨areaIndex (1,2,5),true,(320839/1000000)⟩, ⟨areaIndex (4,5,9),true,(137359/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 57, 318, 321, 51, 16],⟨areaIndex (2,5,7),true,(172197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 58, 319, 322, 257, 315],⟨areaIndex (3,5,7),false,(152713/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[9, 59, 320, 323, 290, 35, 13],⟨areaIndex (5,7,9),false,(276183/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[259, 17, 2, 324, 20, 13],⟨areaIndex (1,2,7),true,(93809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[16, 26, 319, 322, 13, 23, 22],⟨areaIndex (0,5,7),true,(343363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[293, 18, 320, 4, 50, 319, 317],⟨areaIndex (3,4,7),true,(8691/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[294, 310, 10, 41, 51, 320, 318],⟨areaIndex (3,4,8),true,(63027/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[295, 311, 11, 42, 58, 40],⟨areaIndex (3,5,8),true,(98633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[5, 14, 312, 314, 3, 26],⟨areaIndex (0,5,8),true,(137699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[6, 15, 313, 315, 8, 59],⟨areaIndex (2,5,8),true,(9259/62500)⟩⟩,
   .regular ⟨.polynomial 32,[15, 316],⟨areaIndex (2,3,5),true,(708277/1000000)⟩⟩, .regular ⟨.polynomial 33,[16, 317],⟨areaIndex (2,5,9),true,(708277/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(708277/1000000)⟩, ⟨areaIndex (2,3,5),true,(708277/1000000)⟩, ⟨areaIndex (2,5,8),true,(9259/62500)⟩,
   ⟨areaIndex (0,5,8),true,(137699/1000000)⟩, ⟨areaIndex (3,5,8),true,(98633/1000000)⟩, ⟨areaIndex (3,4,8),true,(63027/500000)⟩,
   ⟨areaIndex (3,4,7),true,(8691/40000)⟩, ⟨areaIndex (0,5,7),true,(343363/1000000)⟩, ⟨areaIndex (1,2,7),true,(93809/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(276183/500000)⟩, ⟨areaIndex (3,5,7),false,(152713/250000)⟩, ⟨areaIndex (2,5,7),true,(172197/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 53,[12, 14, 333],⟨areaIndex (0,2,3),true,(76463/200000)⟩⟩, .regular ⟨.polynomial 59,[43, 4, 5],⟨areaIndex (0,3,5),true,(19013/40000)⟩⟩,
   .regular ⟨.polynomial 34,[349, 5, 322],⟨areaIndex (0,4,5),true,(323699/1000000)⟩⟩, .regular ⟨.polynomial 54,[6, 44, 319],⟨areaIndex (0,5,9),true,(478937/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[12, 44, 337],⟨areaIndex (1,2,3),true,(80393/250000)⟩⟩, .regular ⟨.polynomial 35,[338, 335, 11],⟨areaIndex (2,3,4),true,(16131/40000)⟩⟩,
   .regular ⟨.polynomial 36,[44, 8, 326],⟨areaIndex (2,4,5),true,(100521/250000)⟩⟩, .regular ⟨.polynomial 37,[327, 20, 325],⟨areaIndex (4,5,7),true,(301121/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[326, 324, 26],⟨areaIndex (5,7,9),true,(350129/1000000)⟩⟩, .regular ⟨.polynomial 3,[8, 339, 360, 342, 28],⟨areaIndex (0,2,7),true,(61419/500000)⟩⟩,
   .regular ⟨.polynomial 67,[5, 3, 32, 4, 278],⟨areaIndex (1,2,4),true,(285209/1000000)⟩⟩, .regular ⟨.polynomial 68,[6, 341, 0, 344, 30],⟨areaIndex (1,2,7),true,(9423/100000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(9423/100000)⟩, ⟨areaIndex (1,2,4),true,(285209/1000000)⟩, ⟨areaIndex (0,2,7),true,(61419/500000)⟩,
   ⟨areaIndex (5,7,9),true,(350129/1000000)⟩, ⟨areaIndex (4,5,7),true,(301121/1000000)⟩, ⟨areaIndex (2,4,5),true,(100521/250000)⟩,
   ⟨areaIndex (2,3,4),true,(16131/40000)⟩, ⟨areaIndex (1,2,3),true,(80393/250000)⟩, ⟨areaIndex (0,5,9),true,(478937/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(323699/1000000)⟩, ⟨areaIndex (0,3,5),true,(19013/40000)⟩, ⟨areaIndex (0,2,3),true,(76463/200000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 60,[13, 342, 345, 5, 31],⟨areaIndex (2,5,7),true,(172433/1000000)⟩⟩, .regular ⟨.polynomial 61,[11, 335, 27, 58, 23],⟨areaIndex (0,3,9),true,(27001/250000)⟩⟩,
   .regular ⟨.polynomial 39,[353, 336, 54, 59, 24],⟨areaIndex (1,3,9),true,(60553/500000)⟩⟩, .regular ⟨.polynomial 40,[366, 341, 12, 9, 35],⟨areaIndex (0,3,4),true,(280533/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[23, 332, 12, 334, 25],⟨areaIndex (0,5,8),true,(138447/1000000)⟩⟩, .regular ⟨.polynomial 8,[4, 333, 17, 335, 26],⟨areaIndex (2,5,8),true,(74141/500000)⟩⟩,
   .regular ⟨.polynomial 9,[350, 41, 18, 342, 42],⟨areaIndex (3,5,9),true,(131323/1000000)⟩⟩, .regular ⟨.polynomial 57,[0, 370, 19, 3, 351, 16, 287],⟨areaIndex (0,4,9),true,(38929/125000)⟩⟩,
   .regular ⟨.polynomial 63,[338, 47, 336, 350, 11, 58, 40],⟨areaIndex (7,8,9),true,(42103/250000)⟩⟩, .regular ⟨.polynomial 44,[5, 3, 26, 42, 368, 22, 41],⟨areaIndex (0,3,8),true,(61463/250000)⟩⟩,
   .regular ⟨.polynomial 12,[369, 22, 59, 43, 2, 4, 42],⟨areaIndex (0,8,9),true,(51161/200000)⟩⟩, .regular ⟨.polynomial 13,[345, 45, 359, 24, 8, 10, 323],⟨areaIndex (1,3,7),true,(135339/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(135339/1000000)⟩, ⟨areaIndex (0,8,9),true,(51161/200000)⟩, ⟨areaIndex (0,3,8),true,(61463/250000)⟩,
   ⟨areaIndex (7,8,9),true,(42103/250000)⟩, ⟨areaIndex (0,4,9),true,(38929/125000)⟩, ⟨areaIndex (3,5,9),true,(131323/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(74141/500000)⟩, ⟨areaIndex (0,5,8),true,(138447/1000000)⟩, ⟨areaIndex (0,3,4),true,(280533/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(60553/500000)⟩, ⟨areaIndex (0,3,9),true,(27001/250000)⟩, ⟨areaIndex (2,5,7),true,(172433/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 15,[380, 344, 363, 371, 378, 29, 337],⟨areaIndex (1,4,8),true,(97803/1000000)⟩⟩, .regular ⟨.polynomial 46,[24, 345, 26, 372, 46, 30, 338],⟨areaIndex (2,4,8),true,(16293/100000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 0, 26, 31, 358, 346, 294],⟨areaIndex (4,8,9),true,(131561/1000000)⟩⟩, .regular ⟨.polynomial 64,[21, 343, 351, 9, 359, 347, 51],⟨areaIndex (3,5,8),true,(1564/15625)⟩⟩,
   .regular ⟨.polynomial 65,[385, 19, 49, 364, 382, 355, 336],⟨areaIndex (0,7,9),true,(99491/1000000)⟩⟩, .regular ⟨.polynomial 17,[23, 20, 355, 356, 22, 351, 297],⟨areaIndex (4,7,9),true,(5161/25000)⟩⟩,
   .regular ⟨.polynomial 58,[20, 44, 363],⟨areaIndex (0,2,3),true,(383141/1000000)⟩⟩, .regular ⟨.polynomial 18,[21, 2, 358],⟨areaIndex (0,2,9),true,(315329/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[379, 15, 352],⟨areaIndex (0,4,5),true,(324447/1000000)⟩⟩, .regular ⟨.polynomial 19,[16, 10, 349],⟨areaIndex (0,5,9),true,(121813/250000)⟩⟩,
   .regular ⟨.polynomial 20,[22, 10, 367],⟨areaIndex (1,2,3),true,(322569/1000000)⟩⟩, .regular ⟨.polynomial 50,[9, 17, 355],⟨areaIndex (2,4,5),true,(101053/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(101053/250000)⟩, ⟨areaIndex (1,2,3),true,(322569/1000000)⟩, ⟨areaIndex (0,5,9),true,(121813/250000)⟩,
   ⟨areaIndex (0,4,5),true,(324447/1000000)⟩, ⟨areaIndex (0,2,9),true,(315329/1000000)⟩, ⟨areaIndex (0,2,3),true,(383141/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(5161/25000)⟩, ⟨areaIndex (0,7,9),true,(99491/1000000)⟩, ⟨areaIndex (3,5,8),true,(1564/15625)⟩,
   ⟨areaIndex (4,8,9),true,(131561/1000000)⟩, ⟨areaIndex (2,4,8),true,(16293/100000)⟩, ⟨areaIndex (1,4,8),true,(97803/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 23,[366, 363, 6],⟨areaIndex (2,4,9),true,(9811/25000)⟩⟩, .regular ⟨.polynomial 51,[9, 52, 355],⟨areaIndex (3,5,7),true,(100049/250000)⟩⟩,
   .regular ⟨.polynomial 25,[356, 354, 17],⟨areaIndex (5,7,9),true,(88603/250000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (2,4,9),false,(148947/250000)⟩⟩,
   .support 28 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [32, 49] ⟨areaIndex (4,5,9),true,(138531/1000000)⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (1,2,5),true,(322569/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[9],⟨areaIndex (0,2,5),true,(324447/1000000)⟩⟩, .regular ⟨.polynomial 52,[37],⟨areaIndex (2,4,5),false,(23869/40000)⟩⟩,
   .regular ⟨.polynomial 52,[8],⟨areaIndex (2,3,4),false,(148947/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[357, 365, 28, 392, 35, 375, 32],⟨areaIndex (2,7,8),true,(108951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[358, 366, 29, 393, 14, 9, 46],⟨areaIndex (2,8,9),true,(48681/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[359, 367, 30, 394, 61, 53, 9],⟨areaIndex (3,7,8),true,(663/3125)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(663/3125)⟩, ⟨areaIndex (2,8,9),true,(48681/125000)⟩, ⟨areaIndex (2,7,8),true,(108951/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(148947/250000)⟩, ⟨areaIndex (2,4,5),false,(23869/40000)⟩, ⟨areaIndex (0,2,5),true,(324447/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(322569/1000000)⟩, ⟨areaIndex (4,5,9),true,(138531/1000000)⟩, ⟨areaIndex (2,4,9),false,(148947/250000)⟩,
   ⟨areaIndex (5,7,9),true,(88603/250000)⟩, ⟨areaIndex (3,5,7),true,(100049/250000)⟩, ⟨areaIndex (2,4,9),true,(9811/25000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[355, 375, 384, 36, 404, 17, 34],⟨areaIndex (0,3,7),true,(171199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[356, 376, 385, 37, 24, 23, 22],⟨areaIndex (4,7,8),true,(11581/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[5, 56, 380, 383, 19, 401],⟨areaIndex (0,2,7),true,(123601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[6, 57, 381, 384, 16, 40],⟨areaIndex (1,2,7),true,(94871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 58, 382, 385, 53, 16],⟨areaIndex (2,5,7),true,(86827/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 59, 383, 386, 321, 379],⟨areaIndex (3,5,7),false,(304663/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[9, 60, 384, 387, 354, 35, 13],⟨areaIndex (5,7,9),false,(550403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[15, 25, 382, 385, 12, 22, 21],⟨areaIndex (0,5,7),true,(17493/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[356, 17, 383, 3, 50, 382, 380],⟨areaIndex (3,4,7),true,(27581/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[357, 373, 10, 39, 51, 383, 381],⟨areaIndex (3,4,8),true,(25299/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[3, 37, 374, 376, 2, 24],⟨areaIndex (0,5,8),true,(35361/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[4, 38, 375, 377, 6, 59],⟨areaIndex (2,5,8),true,(149017/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(149017/1000000)⟩, ⟨areaIndex (0,5,8),true,(35361/250000)⟩, ⟨areaIndex (3,4,8),true,(25299/200000)⟩,
   ⟨areaIndex (3,4,7),true,(27581/125000)⟩, ⟨areaIndex (0,5,7),true,(17493/50000)⟩, ⟨areaIndex (5,7,9),false,(550403/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(304663/500000)⟩, ⟨areaIndex (2,5,7),true,(86827/500000)⟩, ⟨areaIndex (1,2,7),true,(94871/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(123601/1000000)⟩, ⟨areaIndex (4,7,8),true,(11581/100000)⟩, ⟨areaIndex (0,3,7),true,(171199/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 32,[14, 378],⟨areaIndex (2,3,5),true,(708801/1000000)⟩⟩, .regular ⟨.polynomial 33,[15, 379],⟨areaIndex (2,5,9),true,(708801/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[11, 13, 395],⟨areaIndex (0,2,3),true,(1939/5000)⟩⟩, .regular ⟨.polynomial 59,[41, 4, 35],⟨areaIndex (0,3,5),true,(15231/31250)⟩⟩,
   .regular ⟨.polynomial 34,[411, 5, 384],⟨areaIndex (0,4,5),true,(81861/250000)⟩⟩, .regular ⟨.polynomial 54,[6, 42, 381],⟨areaIndex (0,5,9),true,(490249/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[14, 42, 399],⟨areaIndex (1,2,3),true,(32321/100000)⟩⟩, .regular ⟨.polynomial 35,[400, 397, 10],⟨areaIndex (2,3,4),true,(50831/125000)⟩⟩,
   .regular ⟨.polynomial 36,[42, 8, 388],⟨areaIndex (2,4,5),true,(404947/1000000)⟩⟩, .regular ⟨.polynomial 37,[389, 19, 387],⟨areaIndex (4,5,7),true,(30181/100000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 400, 421, 403, 25],⟨areaIndex (0,2,7),true,(15541/125000)⟩⟩, .regular ⟨.polynomial 67,[4, 2, 29, 3, 339],⟨areaIndex (1,2,4),true,(72231/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(72231/250000)⟩, ⟨areaIndex (0,2,7),true,(15541/125000)⟩, ⟨areaIndex (4,5,7),true,(30181/100000)⟩,
   ⟨areaIndex (2,4,5),true,(404947/1000000)⟩, ⟨areaIndex (2,3,4),true,(50831/125000)⟩, ⟨areaIndex (1,2,3),true,(32321/100000)⟩,
   ⟨areaIndex (0,5,9),true,(490249/1000000)⟩, ⟨areaIndex (0,4,5),true,(81861/250000)⟩, ⟨areaIndex (0,3,5),true,(15231/31250)⟩,
   ⟨areaIndex (0,2,3),true,(1939/5000)⟩, ⟨areaIndex (2,5,9),true,(708801/1000000)⟩, ⟨areaIndex (2,3,5),true,(708801/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 68,[5, 402, 0, 405, 27],⟨areaIndex (1,2,7),true,(95551/1000000)⟩⟩, .regular ⟨.polynomial 60,[12, 403, 406, 4, 28],⟨areaIndex (2,5,7),true,(173851/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[10, 396, 25, 55, 20],⟨areaIndex (0,3,9),true,(55643/500000)⟩⟩, .regular ⟨.polynomial 39,[414, 397, 51, 56, 21],⟨areaIndex (1,3,9),true,(121799/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[427, 402, 11, 8, 32],⟨areaIndex (0,3,4),true,(71709/250000)⟩⟩, .regular ⟨.polynomial 56,[21, 393, 11, 395, 22],⟨areaIndex (0,5,8),true,(2839/20000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 394, 16, 396, 23],⟨areaIndex (2,5,8),true,(149139/1000000)⟩⟩, .regular ⟨.polynomial 9,[411, 38, 17, 403, 39],⟨areaIndex (3,5,9),true,(16533/125000)⟩⟩,
   .regular ⟨.polynomial 57,[0, 431, 18, 3, 412, 15, 348],⟨areaIndex (0,4,9),true,(19833/62500)⟩⟩, .regular ⟨.polynomial 63,[399, 44, 397, 411, 42, 55, 37],⟨areaIndex (7,8,9),true,(21553/125000)⟩⟩,
   .regular ⟨.polynomial 44,[5, 3, 24, 39, 429, 21, 38],⟨areaIndex (0,3,8),true,(62733/250000)⟩⟩, .regular ⟨.polynomial 12,[430, 21, 56, 40, 2, 4, 39],⟨areaIndex (0,8,9),true,(65327/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(65327/250000)⟩, ⟨areaIndex (0,3,8),true,(62733/250000)⟩, ⟨areaIndex (7,8,9),true,(21553/125000)⟩,
   ⟨areaIndex (0,4,9),true,(19833/62500)⟩, ⟨areaIndex (3,5,9),true,(16533/125000)⟩, ⟨areaIndex (2,5,8),true,(149139/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(2839/20000)⟩, ⟨areaIndex (0,3,4),true,(71709/250000)⟩, ⟨areaIndex (1,3,9),true,(121799/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(55643/500000)⟩, ⟨areaIndex (2,5,7),true,(173851/1000000)⟩, ⟨areaIndex (1,2,7),true,(95551/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 13,[406, 42, 420, 23, 8, 10, 384],⟨areaIndex (1,3,7),true,(135921/1000000)⟩⟩, .regular ⟨.polynomial 15,[441, 405, 424, 432, 439, 27, 398],⟨areaIndex (1,4,8),true,(1957/20000)⟩⟩,
   .regular ⟨.polynomial 46,[23, 406, 25, 433, 43, 28, 399],⟨areaIndex (2,4,8),true,(164489/1000000)⟩⟩, .regular ⟨.polynomial 47,[7, 0, 25, 29, 419, 407, 355],⟨areaIndex (4,8,9),true,(1059/8000)⟩⟩,
   .regular ⟨.polynomial 64,[20, 404, 412, 9, 420, 408, 48],⟨areaIndex (3,5,8),true,(12659/125000)⟩⟩, .regular ⟨.polynomial 65,[446, 50, 46, 425, 443, 416, 397],⟨areaIndex (0,7,9),true,(12591/125000)⟩⟩,
   .regular ⟨.polynomial 17,[22, 51, 416, 417, 21, 412, 358],⟨areaIndex (4,7,9),true,(41991/200000)⟩⟩, .regular ⟨.polynomial 58,[20, 42, 424],⟨areaIndex (0,2,3),true,(388527/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[21, 2, 419],⟨areaIndex (0,2,9),true,(39757/125000)⟩⟩, .regular ⟨.polynomial 49,[440, 15, 413],⟨areaIndex (0,4,5),true,(6559/20000)⟩⟩,
   .regular ⟨.polynomial 19,[16, 10, 410],⟨areaIndex (0,5,9),true,(248129/500000)⟩⟩, .regular ⟨.polynomial 20,[22, 10, 428],⟨areaIndex (1,2,3),true,(40559/125000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(40559/125000)⟩, ⟨areaIndex (0,5,9),true,(248129/500000)⟩, ⟨areaIndex (0,4,5),true,(6559/20000)⟩,
   ⟨areaIndex (0,2,9),true,(39757/125000)⟩, ⟨areaIndex (0,2,3),true,(388527/1000000)⟩, ⟨areaIndex (4,7,9),true,(41991/200000)⟩,
   ⟨areaIndex (0,7,9),true,(12591/125000)⟩, ⟨areaIndex (3,5,8),true,(12659/125000)⟩, ⟨areaIndex (4,8,9),true,(1059/8000)⟩,
   ⟨areaIndex (2,4,8),true,(164489/1000000)⟩, ⟨areaIndex (1,4,8),true,(1957/20000)⟩, ⟨areaIndex (1,3,7),true,(135921/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 50,[9, 17, 416],⟨areaIndex (2,4,5),true,(101657/250000)⟩⟩, .regular ⟨.polynomial 23,[427, 424, 6],⟨areaIndex (2,4,9),true,(79191/200000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 50, 416],⟨areaIndex (3,5,7),true,(12701/31250)⟩⟩, .regular ⟨.polynomial 25,[417, 415, 17],⟨areaIndex (5,7,9),true,(44803/125000)⟩⟩,
   .regular ⟨.polynomial 26,[3],⟨areaIndex (2,4,9),false,(148343/250000)⟩⟩, .support 28 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [31, 46] ⟨areaIndex (4,5,9),true,(139427/1000000)⟩,
   .regular ⟨.polynomial 29,[6],⟨areaIndex (1,2,5),true,(40559/125000)⟩⟩, .regular ⟨.polynomial 30,[9],⟨areaIndex (0,2,5),true,(6559/20000)⟩⟩,
   .regular ⟨.polynomial 52,[36],⟨areaIndex (2,4,5),false,(74169/125000)⟩⟩, .regular ⟨.polynomial 52,[8],⟨areaIndex (2,3,4),false,(148343/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[418, 426, 28, 453, 35, 436, 32],⟨areaIndex (2,7,8),true,(7/64)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[419, 427, 29, 454, 14, 9, 45],⟨areaIndex (2,8,9),true,(392453/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(392453/1000000)⟩, ⟨areaIndex (2,7,8),true,(7/64)⟩, ⟨areaIndex (2,3,4),false,(148343/250000)⟩,
   ⟨areaIndex (2,4,5),false,(74169/125000)⟩, ⟨areaIndex (0,2,5),true,(6559/20000)⟩, ⟨areaIndex (1,2,5),true,(40559/125000)⟩,
   ⟨areaIndex (4,5,9),true,(139427/1000000)⟩, ⟨areaIndex (2,4,9),false,(148343/250000)⟩, ⟨areaIndex (5,7,9),true,(44803/125000)⟩,
   ⟨areaIndex (3,5,7),true,(12701/31250)⟩, ⟨areaIndex (2,4,9),true,(79191/200000)⟩, ⟨areaIndex (2,4,5),true,(101657/250000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[420, 428, 30, 455, 59, 51, 9],⟨areaIndex (3,7,8),true,(54139/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[416, 436, 445, 36, 465, 17, 34],⟨areaIndex (0,3,7),true,(174267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[417, 437, 446, 37, 24, 23, 22],⟨areaIndex (4,7,8),true,(116361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[5, 54, 441, 444, 19, 462],⟨areaIndex (0,2,7),true,(31237/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[6, 55, 442, 445, 16, 40],⟨areaIndex (1,2,7),true,(48069/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 56, 443, 446, 52, 16],⟨areaIndex (2,5,7),true,(87411/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 57, 444, 447, 382, 440],⟨areaIndex (3,5,7),false,(304057/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[9, 58, 445, 448, 415, 35, 13],⟨areaIndex (5,7,9),false,(34303/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[15, 25, 443, 446, 12, 22, 21],⟨areaIndex (0,5,7),true,(354329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[417, 17, 444, 3, 49, 443, 441],⟨areaIndex (3,4,7),true,(27937/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[418, 434, 10, 39, 50, 444, 442],⟨areaIndex (3,4,8),true,(126859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[3, 37, 435, 437, 2, 24],⟨areaIndex (0,5,8),true,(2252/15625)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(2252/15625)⟩, ⟨areaIndex (3,4,8),true,(126859/1000000)⟩, ⟨areaIndex (3,4,7),true,(27937/125000)⟩,
   ⟨areaIndex (0,5,7),true,(354329/1000000)⟩, ⟨areaIndex (5,7,9),false,(34303/62500)⟩, ⟨areaIndex (3,5,7),false,(304057/500000)⟩,
   ⟨areaIndex (2,5,7),true,(87411/500000)⟩, ⟨areaIndex (1,2,7),true,(48069/500000)⟩, ⟨areaIndex (0,2,7),true,(31237/250000)⟩,
   ⟨areaIndex (4,7,8),true,(116361/1000000)⟩, ⟨areaIndex (0,3,7),true,(174267/1000000)⟩, ⟨areaIndex (3,7,8),true,(54139/250000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[4, 38, 436, 438, 6, 58],⟨areaIndex (2,5,8),true,(74863/500000)⟩⟩, .regular ⟨.polynomial 32,[14, 439],⟨areaIndex (2,3,5),true,(28369/40000)⟩⟩,
   .regular ⟨.polynomial 33,[15, 440],⟨areaIndex (2,5,9),true,(28369/40000)⟩⟩, .regular ⟨.polynomial 53,[11, 13, 456],⟨areaIndex (0,2,3),true,(78443/200000)⟩⟩,
   .regular ⟨.polynomial 59,[41, 4, 35],⟨areaIndex (0,3,5),true,(124083/250000)⟩⟩, .regular ⟨.polynomial 34,[472, 5, 445],⟨areaIndex (0,4,5),true,(20633/62500)⟩⟩,
   .regular ⟨.polynomial 54,[6, 42, 442],⟨areaIndex (0,5,9),true,(124609/250000)⟩⟩, .regular ⟨.polynomial 66,[14, 42, 460],⟨areaIndex (1,2,3),true,(325059/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[461, 458, 10],⟨areaIndex (2,3,4),true,(51187/125000)⟩⟩, .regular ⟨.polynomial 36,[42, 8, 449],⟨areaIndex (2,4,5),true,(81443/200000)⟩⟩,
   .regular ⟨.polynomial 37,[450, 19, 448],⟨areaIndex (4,5,7),true,(302361/1000000)⟩⟩, .regular ⟨.polynomial 3,[7, 461, 482, 464, 25],⟨areaIndex (0,2,7),true,(62763/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(62763/500000)⟩, ⟨areaIndex (4,5,7),true,(302361/1000000)⟩, ⟨areaIndex (2,4,5),true,(81443/200000)⟩,
   ⟨areaIndex (2,3,4),true,(51187/125000)⟩, ⟨areaIndex (1,2,3),true,(325059/1000000)⟩, ⟨areaIndex (0,5,9),true,(124609/250000)⟩,
   ⟨areaIndex (0,4,5),true,(20633/62500)⟩, ⟨areaIndex (0,3,5),true,(124083/250000)⟩, ⟨areaIndex (0,2,3),true,(78443/200000)⟩,
   ⟨areaIndex (2,5,9),true,(28369/40000)⟩, ⟨areaIndex (2,3,5),true,(28369/40000)⟩, ⟨areaIndex (2,5,8),true,(74863/500000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 67,[4, 2, 29, 3, 400],⟨areaIndex (1,2,4),true,(58487/200000)⟩⟩, .regular ⟨.polynomial 68,[5, 463, 0, 466, 27],⟨areaIndex (1,2,7),true,(4839/50000)⟩⟩,
   .regular ⟨.polynomial 60,[12, 464, 467, 4, 28],⟨areaIndex (2,5,7),true,(174981/1000000)⟩⟩, .regular ⟨.polynomial 61,[10, 457, 25, 55, 20],⟨areaIndex (0,3,9),true,(113807/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[475, 458, 51, 56, 21],⟨areaIndex (1,3,9),true,(61189/500000)⟩⟩, .regular ⟨.polynomial 40,[488, 463, 11, 8, 32],⟨areaIndex (0,3,4),true,(29189/100000)⟩⟩,
   .regular ⟨.polynomial 56,[21, 454, 11, 456, 22],⟨areaIndex (0,5,8),true,(144497/1000000)⟩⟩, .regular ⟨.polynomial 8,[4, 455, 16, 457, 23],⟨areaIndex (2,5,8),true,(5993/40000)⟩⟩,
   .regular ⟨.polynomial 9,[472, 38, 17, 464, 39],⟨areaIndex (3,5,9),true,(13301/100000)⟩⟩, .regular ⟨.polynomial 57,[0, 492, 18, 3, 473, 15, 409],⟨areaIndex (0,4,9),true,(12881/40000)⟩⟩,
   .regular ⟨.polynomial 63,[460, 44, 458, 472, 42, 55, 37],⟨areaIndex (7,8,9),true,(175999/1000000)⟩⟩, .regular ⟨.polynomial 44,[5, 3, 24, 39, 490, 21, 38],⟨areaIndex (0,3,8),true,(254981/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(254981/1000000)⟩, ⟨areaIndex (7,8,9),true,(175999/1000000)⟩, ⟨areaIndex (0,4,9),true,(12881/40000)⟩,
   ⟨areaIndex (3,5,9),true,(13301/100000)⟩, ⟨areaIndex (2,5,8),true,(5993/40000)⟩, ⟨areaIndex (0,5,8),true,(144497/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(29189/100000)⟩, ⟨areaIndex (1,3,9),true,(61189/500000)⟩, ⟨areaIndex (0,3,9),true,(113807/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(174981/1000000)⟩, ⟨areaIndex (1,2,7),true,(4839/50000)⟩, ⟨areaIndex (1,2,4),true,(58487/200000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 12,[491, 21, 56, 40, 2, 4, 39],⟨areaIndex (0,8,9),true,(265639/1000000)⟩⟩, .regular ⟨.polynomial 13,[467, 42, 481, 23, 8, 10, 445],⟨areaIndex (1,3,7),true,(2729/20000)⟩⟩,
   .regular ⟨.polynomial 15,[502, 466, 485, 493, 500, 27, 459],⟨areaIndex (1,4,8),true,(97889/1000000)⟩⟩, .regular ⟨.polynomial 46,[23, 467, 25, 494, 43, 28, 460],⟨areaIndex (2,4,8),true,(82827/500000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 0, 25, 29, 480, 468, 416],⟨areaIndex (4,8,9),true,(5321/40000)⟩⟩, .regular ⟨.polynomial 64,[20, 465, 473, 9, 481, 469, 48],⟨areaIndex (3,5,8),true,(102239/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[507, 50, 46, 486, 504, 477, 458],⟨areaIndex (0,7,9),true,(25427/250000)⟩⟩, .regular ⟨.polynomial 17,[22, 51, 477, 478, 21, 473, 419],⟨areaIndex (4,7,9),true,(26639/125000)⟩⟩,
   .regular ⟨.polynomial 58,[20, 42, 485],⟨areaIndex (0,2,3),true,(392793/1000000)⟩⟩, .regular ⟨.polynomial 18,[21, 2, 480],⟨areaIndex (0,2,9),true,(160117/500000)⟩⟩,
   .regular ⟨.polynomial 49,[501, 15, 474],⟨areaIndex (0,4,5),true,(330497/1000000)⟩⟩, .regular ⟨.polynomial 19,[16, 10, 471],⟨areaIndex (0,5,9),true,(15723/31250)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(15723/31250)⟩, ⟨areaIndex (0,4,5),true,(330497/1000000)⟩, ⟨areaIndex (0,2,9),true,(160117/500000)⟩,
   ⟨areaIndex (0,2,3),true,(392793/1000000)⟩, ⟨areaIndex (4,7,9),true,(26639/125000)⟩, ⟨areaIndex (0,7,9),true,(25427/250000)⟩,
   ⟨areaIndex (3,5,8),true,(102239/1000000)⟩, ⟨areaIndex (4,8,9),true,(5321/40000)⟩, ⟨areaIndex (2,4,8),true,(82827/500000)⟩,
   ⟨areaIndex (1,4,8),true,(97889/1000000)⟩, ⟨areaIndex (1,3,7),true,(2729/20000)⟩, ⟨areaIndex (0,8,9),true,(265639/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 20,[22, 10, 489],⟨areaIndex (1,2,3),true,(32623/100000)⟩⟩, .regular ⟨.polynomial 50,[9, 17, 477],⟨areaIndex (2,4,5),true,(408479/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[488, 485, 6],⟨areaIndex (2,4,9),true,(49889/125000)⟩⟩, .regular ⟨.polynomial 51,[9, 50, 477],⟨areaIndex (3,5,7),true,(82359/200000)⟩⟩,
   .regular ⟨.polynomial 25,[478, 476, 17],⟨areaIndex (5,7,9),true,(361999/1000000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (2,4,9),false,(591521/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[60],⟨areaIndex (2,5,9),false,(860573/1000000)⟩⟩, .support 28 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [32, 47] ⟨areaIndex (4,5,9),true,(140141/1000000)⟩,
   .regular ⟨.polynomial 29,[7],⟨areaIndex (1,2,5),true,(32623/100000)⟩⟩, .regular ⟨.polynomial 30,[10],⟨areaIndex (0,2,5),true,(330497/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[37],⟨areaIndex (2,4,5),false,(73813/125000)⟩⟩, .regular ⟨.polynomial 52,[9],⟨areaIndex (2,3,4),false,(591521/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(591521/1000000)⟩, ⟨areaIndex (2,4,5),false,(73813/125000)⟩, ⟨areaIndex (0,2,5),true,(330497/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(32623/100000)⟩, ⟨areaIndex (4,5,9),true,(140141/1000000)⟩, ⟨areaIndex (2,5,9),false,(860573/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(591521/1000000)⟩, ⟨areaIndex (5,7,9),true,(361999/1000000)⟩, ⟨areaIndex (3,5,7),true,(82359/200000)⟩,
   ⟨areaIndex (2,4,9),true,(49889/125000)⟩, ⟨areaIndex (2,4,5),true,(408479/1000000)⟩, ⟨areaIndex (1,2,3),true,(32623/100000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[480, 488, 29, 515, 36, 498, 33],⟨areaIndex (2,7,8),true,(21943/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[481, 489, 30, 516, 15, 10, 46],⟨areaIndex (2,8,9),true,(394909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[482, 490, 31, 517, 60, 52, 10],⟨areaIndex (3,7,8),true,(220107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[478, 498, 507, 37, 527, 18, 35],⟨areaIndex (0,3,7),true,(22081/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[479, 499, 508, 38, 25, 24, 23],⟨areaIndex (4,7,8),true,(116803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[5, 55, 503, 506, 20, 524],⟨areaIndex (0,2,7),true,(12601/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[6, 56, 504, 507, 17, 41],⟨areaIndex (1,2,7),true,(97267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 57, 505, 508, 53, 17],⟨areaIndex (2,5,7),true,(175727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 58, 506, 509, 444, 502],⟨areaIndex (3,5,7),false,(607179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[9, 59, 507, 510, 14, 36, 13],⟨areaIndex (5,7,9),false,(547027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[16, 26, 505, 508, 12, 23, 22],⟨areaIndex (0,5,7),true,(357639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[16, 18, 506, 3, 50, 505, 503],⟨areaIndex (3,4,7),true,(226133/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(226133/1000000)⟩, ⟨areaIndex (0,5,7),true,(357639/1000000)⟩, ⟨areaIndex (5,7,9),false,(547027/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(607179/1000000)⟩, ⟨areaIndex (2,5,7),true,(175727/1000000)⟩, ⟨areaIndex (1,2,7),true,(97267/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(12601/100000)⟩, ⟨areaIndex (4,7,8),true,(116803/1000000)⟩, ⟨areaIndex (0,3,7),true,(22081/125000)⟩,
   ⟨areaIndex (3,7,8),true,(220107/1000000)⟩, ⟨areaIndex (2,8,9),true,(394909/1000000)⟩, ⟨areaIndex (2,7,8),true,(21943/200000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[17, 496, 10, 40, 51, 506, 504],⟨areaIndex (3,4,8),true,(63601/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[3, 38, 497, 499, 2, 25],⟨areaIndex (0,5,8),true,(7317/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[4, 39, 498, 500, 6, 59],⟨areaIndex (2,5,8),true,(3009/20000)⟩⟩, .regular ⟨.polynomial 32,[14, 501],⟨areaIndex (2,3,5),true,(141913/200000)⟩⟩,
   .regular ⟨.polynomial 33,[15, 502],⟨areaIndex (2,5,9),true,(141913/200000)⟩⟩, .regular ⟨.polynomial 53,[11, 13, 518],⟨areaIndex (0,2,3),true,(197829/500000)⟩⟩,
   .regular ⟨.polynomial 59,[42, 4, 36],⟨areaIndex (0,3,5),true,(12589/25000)⟩⟩, .regular ⟨.polynomial 34,[534, 5, 507],⟨areaIndex (0,4,5),true,(16617/50000)⟩⟩,
   .regular ⟨.polynomial 54,[6, 43, 504],⟨areaIndex (0,5,9),true,(504979/1000000)⟩⟩, .regular ⟨.polynomial 66,[14, 43, 522],⟨areaIndex (1,2,3),true,(326717/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[523, 520, 10],⟨areaIndex (2,3,4),true,(412133/1000000)⟩⟩, .regular ⟨.polynomial 36,[43, 8, 511],⟨areaIndex (2,4,5),true,(25569/62500)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(25569/62500)⟩, ⟨areaIndex (2,3,4),true,(412133/1000000)⟩, ⟨areaIndex (1,2,3),true,(326717/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(504979/1000000)⟩, ⟨areaIndex (0,4,5),true,(16617/50000)⟩, ⟨areaIndex (0,3,5),true,(12589/25000)⟩,
   ⟨areaIndex (0,2,3),true,(197829/500000)⟩, ⟨areaIndex (2,5,9),true,(141913/200000)⟩, ⟨areaIndex (2,3,5),true,(141913/200000)⟩,
   ⟨areaIndex (2,5,8),true,(3009/20000)⟩, ⟨areaIndex (0,5,8),true,(7317/50000)⟩, ⟨areaIndex (3,4,8),true,(63601/500000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 37,[512, 19, 510],⟨areaIndex (4,5,7),true,(302803/1000000)⟩⟩, .regular ⟨.polynomial 3,[7, 523, 544, 526, 25],⟨areaIndex (0,2,7),true,(6323/50000)⟩⟩,
   .regular ⟨.polynomial 67,[4, 2, 29, 3, 462],⟨areaIndex (1,2,4),true,(147801/500000)⟩⟩, .regular ⟨.polynomial 68,[5, 525, 0, 528, 27],⟨areaIndex (1,2,7),true,(48921/500000)⟩⟩,
   .regular ⟨.polynomial 60,[12, 526, 529, 4, 28],⟨areaIndex (2,5,7),true,(175879/1000000)⟩⟩, .regular ⟨.polynomial 61,[10, 519, 25, 56, 20],⟨areaIndex (0,3,9),true,(4633/40000)⟩⟩,
   .regular ⟨.polynomial 39,[537, 520, 52, 57, 21],⟨areaIndex (1,3,9),true,(122849/1000000)⟩⟩, .regular ⟨.polynomial 40,[550, 525, 11, 8, 32],⟨areaIndex (0,3,4),true,(74079/250000)⟩⟩,
   .regular ⟨.polynomial 56,[21, 516, 11, 518, 22],⟨areaIndex (0,5,8),true,(146653/1000000)⟩⟩, .regular ⟨.polynomial 8,[4, 517, 16, 519, 23],⟨areaIndex (2,5,8),true,(75267/500000)⟩⟩,
   .regular ⟨.polynomial 9,[534, 38, 17, 526, 40],⟨areaIndex (3,5,9),true,(16699/125000)⟩⟩, .regular ⟨.polynomial 57,[0, 554, 18, 3, 535, 15, 471],⟨areaIndex (0,4,9),true,(163043/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(163043/500000)⟩, ⟨areaIndex (3,5,9),true,(16699/125000)⟩, ⟨areaIndex (2,5,8),true,(75267/500000)⟩,
   ⟨areaIndex (0,5,8),true,(146653/1000000)⟩, ⟨areaIndex (0,3,4),true,(74079/250000)⟩, ⟨areaIndex (1,3,9),true,(122849/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(4633/40000)⟩, ⟨areaIndex (2,5,7),true,(175879/1000000)⟩, ⟨areaIndex (1,2,7),true,(48921/500000)⟩,
   ⟨areaIndex (1,2,4),true,(147801/500000)⟩, ⟨areaIndex (0,2,7),true,(6323/50000)⟩, ⟨areaIndex (4,5,7),true,(302803/1000000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 63,[522, 45, 520, 534, 43, 56, 37],⟨areaIndex (7,8,9),true,(35811/200000)⟩⟩, .regular ⟨.polynomial 12,[552, 20, 56, 39, 1, 3, 38],⟨areaIndex (0,8,9),true,(26933/100000)⟩⟩,
   .regular ⟨.polynomial 13,[528, 41, 542, 22, 7, 9, 43],⟨areaIndex (1,3,7),true,(68521/500000)⟩⟩, .regular ⟨.polynomial 15,[563, 527, 546, 554, 561, 26, 520],⟨areaIndex (1,4,8),true,(48963/500000)⟩⟩,
   .regular ⟨.polynomial 46,[22, 528, 24, 555, 42, 27, 521],⟨areaIndex (2,4,8),true,(1041/6250)⟩⟩, .regular ⟨.polynomial 47,[6, 0, 24, 28, 541, 529, 477],⟨areaIndex (4,8,9),true,(133581/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[19, 526, 534, 8, 542, 530, 48],⟨areaIndex (3,5,8),true,(20617/200000)⟩⟩, .regular ⟨.polynomial 65,[568, 50, 45, 547, 565, 538, 519],⟨areaIndex (0,7,9),true,(102507/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[21, 51, 538, 539, 20, 534, 480],⟨areaIndex (4,7,9),true,(53993/250000)⟩⟩, .regular ⟨.polynomial 58,[19, 41, 546],⟨areaIndex (0,2,3),true,(99027/250000)⟩⟩,
   .regular ⟨.polynomial 18,[20, 2, 541],⟨areaIndex (0,2,9),true,(321967/1000000)⟩⟩, .regular ⟨.polynomial 49,[562, 14, 535],⟨areaIndex (0,4,5),true,(332653/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(332653/1000000)⟩, ⟨areaIndex (0,2,9),true,(321967/1000000)⟩, ⟨areaIndex (0,2,3),true,(99027/250000)⟩,
   ⟨areaIndex (4,7,9),true,(53993/250000)⟩, ⟨areaIndex (0,7,9),true,(102507/1000000)⟩, ⟨areaIndex (3,5,8),true,(20617/200000)⟩,
   ⟨areaIndex (4,8,9),true,(133581/1000000)⟩, ⟨areaIndex (2,4,8),true,(1041/6250)⟩, ⟨areaIndex (1,4,8),true,(48963/500000)⟩,
   ⟨areaIndex (1,3,7),true,(68521/500000)⟩, ⟨areaIndex (0,8,9),true,(26933/100000)⟩, ⟨areaIndex (7,8,9),true,(35811/200000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 19,[15, 10, 532],⟨areaIndex (0,5,9),true,(508983/1000000)⟩⟩, .regular ⟨.polynomial 20,[21, 10, 550],⟨areaIndex (1,2,3),true,(81971/250000)⟩⟩,
   .regular ⟨.polynomial 50,[9, 16, 538],⟨areaIndex (2,4,5),true,(205047/500000)⟩⟩, .regular ⟨.polynomial 23,[549, 546, 6],⟨areaIndex (2,4,9),true,(100493/250000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 49, 538],⟨areaIndex (3,5,7),true,(6503/15625)⟩⟩, .regular ⟨.polynomial 25,[539, 537, 16],⟨areaIndex (5,7,9),true,(73011/200000)⟩⟩,
   .regular ⟨.polynomial 26,[3],⟨areaIndex (2,4,9),false,(294953/500000)⟩⟩, .regular ⟨.polynomial 27,[59],⟨areaIndex (2,5,9),false,(859859/1000000)⟩⟩,
   .support 28 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [31, 46] ⟨areaIndex (4,5,9),true,(28177/200000)⟩, .regular ⟨.polynomial 29,[7],⟨areaIndex (1,2,5),true,(81971/250000)⟩⟩,
   .regular ⟨.polynomial 30,[10],⟨areaIndex (0,2,5),true,(332653/1000000)⟩⟩, .regular ⟨.polynomial 52,[36],⟨areaIndex (2,4,5),false,(587867/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(587867/1000000)⟩, ⟨areaIndex (0,2,5),true,(332653/1000000)⟩, ⟨areaIndex (1,2,5),true,(81971/250000)⟩,
   ⟨areaIndex (4,5,9),true,(28177/200000)⟩, ⟨areaIndex (2,5,9),false,(859859/1000000)⟩, ⟨areaIndex (2,4,9),false,(294953/500000)⟩,
   ⟨areaIndex (5,7,9),true,(73011/200000)⟩, ⟨areaIndex (3,5,7),true,(6503/15625)⟩, ⟨areaIndex (2,4,9),true,(100493/250000)⟩,
   ⟨areaIndex (2,4,5),true,(205047/500000)⟩, ⟨areaIndex (1,2,3),true,(81971/250000)⟩, ⟨areaIndex (0,5,9),true,(508983/1000000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 52,[9],⟨areaIndex (2,3,4),false,(294953/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[541, 549, 28, 576, 35, 559, 32],⟨areaIndex (2,7,8),true,(109983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[542, 550, 29, 577, 15, 10, 45],⟨areaIndex (2,8,9),true,(79393/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[543, 551, 30, 578, 59, 51, 10],⟨areaIndex (3,7,8),true,(223007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[539, 559, 568, 36, 588, 18, 34],⟨areaIndex (0,3,7),true,(35707/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[540, 560, 569, 37, 25, 24, 23],⟨areaIndex (4,7,8),true,(117169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[5, 54, 564, 567, 20, 585],⟨areaIndex (0,2,7),true,(126877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[6, 55, 565, 568, 17, 40],⟨areaIndex (1,2,7),true,(98293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 56, 566, 569, 52, 17],⟨areaIndex (2,5,7),true,(44129/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 57, 567, 570, 505, 563],⟨areaIndex (3,5,7),false,(303179/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[9, 58, 568, 571, 14, 35, 13],⟨areaIndex (5,7,9),false,(54547/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[16, 26, 566, 569, 12, 23, 22],⟨areaIndex (0,5,7),true,(360451/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(360451/1000000)⟩, ⟨areaIndex (5,7,9),false,(54547/100000)⟩, ⟨areaIndex (3,5,7),false,(303179/500000)⟩,
   ⟨areaIndex (2,5,7),true,(44129/250000)⟩, ⟨areaIndex (1,2,7),true,(98293/1000000)⟩, ⟨areaIndex (0,2,7),true,(126877/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(117169/1000000)⟩, ⟨areaIndex (0,3,7),true,(35707/200000)⟩, ⟨areaIndex (3,7,8),true,(223007/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(79393/200000)⟩, ⟨areaIndex (2,7,8),true,(109983/1000000)⟩, ⟨areaIndex (2,3,4),false,(294953/500000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[16, 18, 567, 3, 49, 566, 564],⟨areaIndex (3,4,7),true,(28561/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[17, 557, 10, 39, 50, 567, 565],⟨areaIndex (3,4,8),true,(31879/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[3, 37, 558, 560, 2, 25],⟨areaIndex (0,5,8),true,(74117/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[4, 38, 559, 561, 6, 58],⟨areaIndex (2,5,8),true,(4721/31250)⟩⟩,
   .regular ⟨.polynomial 32,[14, 562],⟨areaIndex (2,3,5),true,(709833/1000000)⟩⟩, .regular ⟨.polynomial 33,[15, 563],⟨areaIndex (2,5,9),true,(709833/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[11, 13, 579],⟨areaIndex (0,2,3),true,(99603/250000)⟩⟩, .regular ⟨.polynomial 34,[594, 4, 567],⟨areaIndex (0,4,5),true,(167117/500000)⟩⟩,
   .regular ⟨.polynomial 54,[5, 42, 564],⟨areaIndex (0,5,9),true,(127641/250000)⟩⟩, .regular ⟨.polynomial 66,[13, 42, 582],⟨areaIndex (1,2,3),true,(65667/200000)⟩⟩,
   .regular ⟨.polynomial 35,[583, 580, 9],⟨areaIndex (2,3,4),true,(51811/125000)⟩⟩, .regular ⟨.polynomial 36,[42, 7, 571],⟨areaIndex (2,4,5),true,(51329/125000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(51329/125000)⟩, ⟨areaIndex (2,3,4),true,(51811/125000)⟩, ⟨areaIndex (1,2,3),true,(65667/200000)⟩,
   ⟨areaIndex (0,5,9),true,(127641/250000)⟩, ⟨areaIndex (0,4,5),true,(167117/500000)⟩, ⟨areaIndex (0,2,3),true,(99603/250000)⟩,
   ⟨areaIndex (2,5,9),true,(709833/1000000)⟩, ⟨areaIndex (2,3,5),true,(709833/1000000)⟩, ⟨areaIndex (2,5,8),true,(4721/31250)⟩,
   ⟨areaIndex (0,5,8),true,(74117/500000)⟩, ⟨areaIndex (3,4,8),true,(31879/250000)⟩, ⟨areaIndex (3,4,7),true,(28561/125000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 37,[572, 18, 570],⟨areaIndex (4,5,7),true,(303169/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 583, 604, 586, 24],⟨areaIndex (0,2,7),true,(3181/25000)⟩⟩,
   .regular ⟨.polynomial 67,[4, 2, 28, 3, 522],⟨areaIndex (1,2,4),true,(37311/125000)⟩⟩, .regular ⟨.polynomial 68,[5, 585, 0, 588, 26],⟨areaIndex (1,2,7),true,(4941/50000)⟩⟩,
   .regular ⟨.polynomial 60,[11, 586, 589, 4, 27],⟨areaIndex (2,5,7),true,(176643/1000000)⟩⟩, .regular ⟨.polynomial 39,[596, 579, 50, 54, 19],⟨areaIndex (1,3,9),true,(123277/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[609, 584, 10, 7, 30],⟨areaIndex (0,3,4),true,(37539/125000)⟩⟩, .regular ⟨.polynomial 56,[19, 575, 10, 577, 20],⟨areaIndex (0,5,8),true,(148503/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 576, 14, 578, 21],⟨areaIndex (2,5,8),true,(151139/1000000)⟩⟩, .regular ⟨.polynomial 9,[593, 36, 15, 585, 38],⟨areaIndex (3,5,9),true,(134117/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[0, 613, 16, 3, 594, 14, 530],⟨areaIndex (0,4,9),true,(82433/250000)⟩⟩, .regular ⟨.polynomial 63,[581, 43, 579, 593, 41, 54, 35],⟨areaIndex (7,8,9),true,(90867/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(90867/500000)⟩, ⟨areaIndex (0,4,9),true,(82433/250000)⟩, ⟨areaIndex (3,5,9),true,(134117/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(151139/1000000)⟩, ⟨areaIndex (0,5,8),true,(148503/1000000)⟩, ⟨areaIndex (0,3,4),true,(37539/125000)⟩,
   ⟨areaIndex (1,3,9),true,(123277/1000000)⟩, ⟨areaIndex (2,5,7),true,(176643/1000000)⟩, ⟨areaIndex (1,2,7),true,(4941/50000)⟩,
   ⟨areaIndex (1,2,4),true,(37311/125000)⟩, ⟨areaIndex (0,2,7),true,(3181/25000)⟩, ⟨areaIndex (4,5,7),true,(303169/1000000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 44,[5, 3, 22, 37, 611, 19, 36],⟨areaIndex (0,3,8),true,(261661/1000000)⟩⟩, .regular ⟨.polynomial 12,[612, 19, 55, 38, 2, 4, 37],⟨areaIndex (0,8,9),true,(17041/62500)⟩⟩,
   .regular ⟨.polynomial 13,[588, 40, 602, 21, 8, 9, 42],⟨areaIndex (1,3,7),true,(137561/1000000)⟩⟩, .regular ⟨.polynomial 46,[20, 587, 22, 614, 40, 25, 580],⟨areaIndex (2,4,8),true,(167319/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[17, 584, 592, 7, 600, 588, 45],⟨areaIndex (3,5,8),true,(51917/500000)⟩⟩, .regular ⟨.polynomial 17,[18, 47, 595, 596, 17, 591, 537],⟨areaIndex (4,7,9),true,(109233/500000)⟩⟩,
   .regular ⟨.polynomial 58,[16, 37, 603],⟨areaIndex (0,2,3),true,(15951/40000)⟩⟩, .regular ⟨.polynomial 49,[618, 11, 591],⟨areaIndex (0,4,5),true,(334503/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[12, 6, 588],⟨areaIndex (0,5,9),true,(514159/1000000)⟩⟩, .regular ⟨.polynomial 20,[17, 6, 606],⟨areaIndex (1,2,3),true,(329381/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[18, 610, 601],⟨areaIndex (1,2,9),true,(14241/50000)⟩⟩, .regular ⟨.polynomial 50,[7, 14, 595],⟨areaIndex (2,4,5),true,(205729/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(205729/500000)⟩, ⟨areaIndex (1,2,9),true,(14241/50000)⟩, ⟨areaIndex (1,2,3),true,(329381/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(514159/1000000)⟩, ⟨areaIndex (0,4,5),true,(334503/1000000)⟩, ⟨areaIndex (0,2,3),true,(15951/40000)⟩,
   ⟨areaIndex (4,7,9),true,(109233/500000)⟩, ⟨areaIndex (3,5,8),true,(51917/500000)⟩, ⟨areaIndex (2,4,8),true,(167319/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(137561/1000000)⟩, ⟨areaIndex (0,8,9),true,(17041/62500)⟩, ⟨areaIndex (0,3,8),true,(261661/1000000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 51,[7, 44, 594],⟨areaIndex (3,5,7),true,(419841/1000000)⟩⟩, .regular ⟨.polynomial 25,[595, 593, 13],⟨areaIndex (5,7,9),true,(183867/500000)⟩⟩,
   .regular ⟨.polynomial 26,[2],⟨areaIndex (2,4,9),false,(294271/500000)⟩⟩, .regular ⟨.polynomial 27,[54],⟨areaIndex (2,5,9),false,(171823/200000)⟩⟩,
   .support 28 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [27, 41] ⟨areaIndex (4,5,9),true,(141517/1000000)⟩, .regular ⟨.polynomial 30,[9],⟨areaIndex (0,2,5),true,(334503/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[31],⟨areaIndex (2,4,5),false,(73189/125000)⟩⟩, .regular ⟨.polynomial 52,[7],⟨areaIndex (2,3,4),false,(294271/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[596, 604, 24, 631, 13, 33, 39],⟨areaIndex (2,3,8),true,(89569/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[1, 44, 615, 618, 11, 30],⟨areaIndex (1,2,7),true,(49607/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[2, 45, 616, 619, 6, 24, 5],⟨areaIndex (5,7,9),false,(10881/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[8, 17, 614, 617, 5, 15, 14],⟨areaIndex (0,5,7),true,(362891/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(362891/1000000)⟩, ⟨areaIndex (5,7,9),false,(10881/20000)⟩, ⟨areaIndex (1,2,7),true,(49607/500000)⟩,
   ⟨areaIndex (2,3,8),true,(89569/200000)⟩, ⟨areaIndex (2,3,4),false,(294271/500000)⟩, ⟨areaIndex (2,4,5),false,(73189/125000)⟩,
   ⟨areaIndex (0,2,5),true,(334503/1000000)⟩, ⟨areaIndex (4,5,9),true,(141517/1000000)⟩, ⟨areaIndex (2,5,9),false,(171823/200000)⟩,
   ⟨areaIndex (2,4,9),false,(294271/500000)⟩, ⟨areaIndex (5,7,9),true,(183867/500000)⟩, ⟨areaIndex (3,5,7),true,(419841/1000000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[1, 24, 604, 606, 0, 15],⟨areaIndex (0,5,8),true,(149923/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(149923/1000000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(261661/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(334503/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(149923/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(514159/1000000)⟩, ⟨areaIndex (1,2,7),true,(49607/500000)⟩, ⟨areaIndex (1,2,9),true,(14241/50000)⟩,
   ⟨areaIndex (1,3,7),true,(137561/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(51811/125000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(89569/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),false,(73189/125000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(709833/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(419841/1000000)⟩, ⟨areaIndex (3,5,8),true,(51917/500000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(183867/500000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hb42 := replayFast_sound hs hx hr hb41 steps41_checked
  have hb43 := replayFast_sound hs hx hr hb42 steps42_checked
  have hb44 := replayFast_sound hs hx hr hb43 steps43_checked
  have hb45 := replayFast_sound hs hx hr hb44 steps44_checked
  have hb46 := replayFast_sound hs hx hr hb45 steps45_checked
  have hb47 := replayFast_sound hs hx hr hb46 steps46_checked
  have hb48 := replayFast_sound hs hx hr hb47 steps47_checked
  have hb49 := replayFast_sound hs hx hr hb48 steps48_checked
  have hb50 := replayFast_sound hs hx hr hb49 steps49_checked
  have hsub : exported.all (state49.contains) = true := by decide +kernel
  intro e he
  exact hb50 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmppppStage0
