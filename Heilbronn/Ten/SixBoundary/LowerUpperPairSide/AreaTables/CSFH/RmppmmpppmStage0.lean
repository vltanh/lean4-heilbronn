module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmmpppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpppmStage0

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
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(110182888647/200000000000)⟩, ⟨areaIndex (3,5,9),false,(266339863/500000000)⟩, ⟨areaIndex (2,5,9),false,(107683528751/125000000000)⟩,
   ⟨areaIndex (2,4,5),false,(76685005881/100000000000)⟩, ⟨areaIndex (2,3,5),false,(119251763/125000000)⟩, ⟨areaIndex (2,3,4),false,(159522873/250000000)⟩,
   ⟨areaIndex (1,5,9),false,(970034819923/1000000000000)⟩, ⟨areaIndex (1,3,9),false,(92071840257/200000000000)⟩, ⟨areaIndex (1,3,5),false,(990052999/1000000000)⟩,
   ⟨areaIndex (1,2,9),false,(512985345121/1000000000000)⟩, ⟨areaIndex (1,2,3),false,(646363573/1000000000)⟩, ⟨areaIndex (0,5,9),false,(173901/200000)⟩,
   ⟨areaIndex (0,4,5),false,(127415001987/200000000000)⟩, ⟨areaIndex (0,3,5),false,(173901/200000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,1,4),false,(59626839963/100000000000)⟩, ⟨areaIndex (0,1,3),false,(178935095119/250000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(15824896599/50000000000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(87079/250000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(40808024547/100000000000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(60691/100000)⟩, ⟨areaIndex (1,3,4),true,(59605529/200000000)⟩,
   ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(89277832077/500000000000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(51085863131/125000000000)⟩, ⟨areaIndex (0,2,3),true,(9151721947/25000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(27690628541/200000000000)⟩, ⟨areaIndex (0,1,3),true,(36290183831/200000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (110182888647/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (266339863/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (107683528751/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (92071840257/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (178935095119/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (2,5,9) false true
      [((-1),[2, 13]), ((-1),[5, 12]), ((1),[2, 5])] (15824896599/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (40808024547/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (89277832077/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 2 4 5 8 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 5 2 3 4 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 7 2 3 5 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 4 3 5 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 5 0 3 4 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 4 1 2 7 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 3 5 0 2 4 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 3 5 2 4 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 4 8 0 1 3 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 9 1 2 3 4

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 7 9 1 2 3 5

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,2,7,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,3,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,2,3,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,3,4,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,4,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,4,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,5,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (3,5,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (4,5,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def terms30 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((121699/200000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((121699/200000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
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

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,2,3) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,2,9) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,3,4) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,3,8) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,4,5) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,4,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (2,5,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (3,5,9) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (4,5,9) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨7,1,2,5,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 0 7 2 3 5 9

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 0 8 2 3 4 5

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 2 3 1 5 7 9

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 5 8 0 2 3 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 5 9 2 3 4 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 7 9 0 1 2 3

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 7 9 2 3 4 5

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (0,2,3,7)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,4,5,8)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (1,2,7,9)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (1,2,9) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (1,4,5) 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (2,3,5) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨5,1,2,4,9⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨7,0,2,5,9⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 1 8 2 3 4 5

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 2 3 4 5 7 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 2 7 1 3 4 5

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 4 8 0 2 3 5

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 5 8 1 2 3 9

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (2,3,5,7)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (3,5,7,9)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (0,3,5) 8

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .fan (0,4,5) 8

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .fan (1,2,3) 7

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .fan (3,5,7) 8

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨1,0,2,3,9⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨5,1,2,4,7⟩

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .plucker ⟨8,1,2,4,5⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨9,1,2,5,7⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨9,1,3,5,7⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .six 0 5 1 2 3 7

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .six 0 8 1 2 3 5

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .six 1 8 2 4 5 7

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .six 1 8 2 4 5 9

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .six 1 9 0 2 3 8

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .six 2 3 0 1 7 9

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .six 2 3 0 5 7 9

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .six 2 3 1 7 8 9

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .six 2 4 0 1 5 9

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .six 2 4 3 7 8 9

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .six 2 8 0 1 5 9

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .six 3 5 1 2 4 8

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .six 3 8 1 5 7 9

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .six 4 8 0 1 2 5

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .six 4 8 0 1 5 9

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .six 4 8 1 2 3 7

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .six 4 8 1 2 5 7

def clause106 : Clause := [(relation106.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   clause30_holds S hbox hs,
   clause31_holds S hbox hs,
   clause32_holds S hbox hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[57, 48, 54, 52, 15],⟨areaIndex (0,2,5),true,(53629/500000)⟩⟩, .regular ⟨.polynomial 1,[58, 41, 55, 45, 17],⟨areaIndex (1,2,5),true,(115111/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[59, 32, 54, 44, 16],⟨areaIndex (1,2,4),true,(100843/500000)⟩⟩, .regular ⟨.polynomial 3,[56, 34, 55, 37, 8],⟨areaIndex (0,2,7),true,(56459/500000)⟩⟩,
   .regular ⟨.polynomial 4,[39, 35, 38, 36, 9],⟨areaIndex (2,5,7),true,(75957/500000)⟩⟩, .regular ⟨.polynomial 5,[58, 26, 54, 38, 9],⟨areaIndex (0,3,9),true,(67127/500000)⟩⟩,
   .regular ⟨.polynomial 6,[58, 25, 53, 38, 18],⟨areaIndex (2,4,8),true,(110507/1000000)⟩⟩, .regular ⟨.polynomial 7,[47, 24, 45, 29, 8],⟨areaIndex (1,5,8),true,(88603/500000)⟩⟩,
   .regular ⟨.polynomial 8,[43, 25, 37, 30, 9],⟨areaIndex (2,5,8),true,(176421/1000000)⟩⟩, .regular ⟨.polynomial 9,[28, 60, 26, 61, 27, 8, 9],⟨areaIndex (0,2,8),true,(67097/500000)⟩⟩,
   .regular ⟨.polynomial 10,[35, 8, 41, 50, 44, 49, 15],⟨areaIndex (1,5,7),true,(29179/200000)⟩⟩, .regular ⟨.polynomial 11,[46, 48, 32, 54, 44, 0, 13],⟨areaIndex (1,3,7),true,(12079/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(12079/100000)⟩, ⟨areaIndex (1,5,7),true,(29179/200000)⟩, ⟨areaIndex (0,2,8),true,(67097/500000)⟩,
   ⟨areaIndex (2,5,8),true,(176421/1000000)⟩, ⟨areaIndex (1,5,8),true,(88603/500000)⟩, ⟨areaIndex (2,4,8),true,(110507/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(67127/500000)⟩, ⟨areaIndex (2,5,7),true,(75957/500000)⟩, ⟨areaIndex (0,2,7),true,(56459/500000)⟩,
   ⟨areaIndex (1,2,4),true,(100843/500000)⟩, ⟨areaIndex (1,2,5),true,(115111/1000000)⟩, ⟨areaIndex (0,2,5),true,(53629/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[34, 42, 29, 48, 33, 5, 15],⟨areaIndex (3,8,9),true,(26969/250000)⟩⟩, .regular ⟨.polynomial 13,[63, 4, 37, 12, 60, 48, 16],⟨areaIndex (0,3,8),true,(138251/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[57, 37, 42, 55, 51, 50, 23],⟨areaIndex (3,4,7),true,(12147/100000)⟩⟩, .regular ⟨.polynomial 15,[67, 37, 62, 50, 5, 41, 28],⟨areaIndex (2,4,8),true,(132293/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[0, 37, 43, 42, 46, 38, 20],⟨areaIndex (4,8,9),true,(23271/250000)⟩⟩, .regular ⟨.polynomial 17,[73, 36, 57, 64, 71, 41, 30],⟨areaIndex (1,4,8),true,(23567/250000)⟩⟩,
   .regular ⟨.polynomial 18,[54, 55, 59, 46, 15, 38, 28],⟨areaIndex (4,7,9),true,(56021/500000)⟩⟩, .regular ⟨.polynomial 19,[54, 56, 59, 47, 17, 39, 29],⟨areaIndex (5,7,9),true,(203739/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 65, 48],⟨areaIndex (0,2,9),true,(149459/500000)⟩⟩, .regular ⟨.polynomial 21,[7, 67, 43],⟨areaIndex (0,3,5),true,(324251/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[65, 10, 56],⟨areaIndex (1,2,3),true,(30679/100000)⟩⟩, .regular ⟨.polynomial 23,[5, 15, 42],⟨areaIndex (1,4,5),true,(182237/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(182237/500000)⟩, ⟨areaIndex (1,2,3),true,(30679/100000)⟩, ⟨areaIndex (0,3,5),true,(324251/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(149459/500000)⟩, ⟨areaIndex (5,7,9),true,(203739/1000000)⟩, ⟨areaIndex (4,7,9),true,(56021/500000)⟩,
   ⟨areaIndex (1,4,8),true,(23567/250000)⟩, ⟨areaIndex (4,8,9),true,(23271/250000)⟩, ⟨areaIndex (2,4,8),true,(132293/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(12147/100000)⟩, ⟨areaIndex (0,3,8),true,(138251/1000000)⟩, ⟨areaIndex (3,8,9),true,(26969/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[58, 55, 9],⟨areaIndex (2,3,4),true,(30747/100000)⟩⟩, .regular ⟨.polynomial 25,[9, 16, 44],⟨areaIndex (2,4,5),true,(200857/500000)⟩⟩,
   .regular ⟨.polynomial 26,[57, 54, 7],⟨areaIndex (2,4,9),true,(149021/500000)⟩⟩, .regular ⟨.polynomial 27,[22, 55, 7],⟨areaIndex (2,5,9),true,(448653/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[50, 15, 45],⟨areaIndex (3,5,9),true,(73469/250000)⟩⟩, .regular ⟨.polynomial 29,[48, 12, 46],⟨areaIndex (4,5,9),true,(69771/250000)⟩⟩,
   .regular ⟨.polynomial 30,[0],⟨areaIndex (2,5,9),false,(180229/250000)⟩⟩, .regular ⟨.polynomial 31,[54],⟨areaIndex (4,5,9),false,(103099/200000)⟩⟩,
   .regular ⟨.polynomial 32,[58],⟨areaIndex (3,5,9),false,(103099/200000)⟩⟩, .regular ⟨.polynomial 33,[10],⟨areaIndex (1,2,5),true,(30679/100000)⟩⟩,
   .regular ⟨.polynomial 34,[82],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 35,[61],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(30679/100000)⟩,
   ⟨areaIndex (3,5,9),false,(103099/200000)⟩, ⟨areaIndex (4,5,9),false,(103099/200000)⟩, ⟨areaIndex (2,5,9),false,(180229/250000)⟩,
   ⟨areaIndex (4,5,9),true,(69771/250000)⟩, ⟨areaIndex (3,5,9),true,(73469/250000)⟩, ⟨areaIndex (2,5,9),true,(448653/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(149021/500000)⟩, ⟨areaIndex (2,4,5),true,(200857/500000)⟩, ⟨areaIndex (2,3,4),true,(30747/100000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[71],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 36,[12],⟨areaIndex (2,4,5),false,(69253/100000)⟩⟩,
   .regular ⟨.polynomial 36,[12],⟨areaIndex (2,3,4),false,(299143/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[51, 58, 85, 86, 95, 80, 79],⟨areaIndex (1,3,8),true,(260577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[52, 59, 86, 87, 93, 15, 75],⟨areaIndex (2,3,8),true,(372449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[53, 60, 87, 88, 37, 72, 36],⟨areaIndex (2,7,8),true,(104507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[54, 61, 88, 89, 21, 15, 14],⟨areaIndex (2,8,9),true,(80039/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[55, 62, 89, 90, 37, 66, 14],⟨areaIndex (3,8,9),true,(64173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[54, 78, 32, 87, 26, 28, 68],⟨areaIndex (4,7,8),true,(4021/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[54, 73, 82, 88, 101, 98, 39],⟨areaIndex (0,3,7),true,(46209/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[55, 74, 83, 89, 87, 21, 69],⟨areaIndex (3,4,7),true,(169051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[56, 75, 84, 90, 7, 6, 3],⟨areaIndex (3,7,8),true,(49143/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(49143/250000)⟩, ⟨areaIndex (3,4,7),true,(169051/1000000)⟩, ⟨areaIndex (0,3,7),true,(46209/250000)⟩,
   ⟨areaIndex (4,7,8),true,(4021/40000)⟩, ⟨areaIndex (3,8,9),true,(64173/500000)⟩, ⟨areaIndex (2,8,9),true,(80039/250000)⟩,
   ⟨areaIndex (2,7,8),true,(104507/1000000)⟩, ⟨areaIndex (2,3,8),true,(372449/1000000)⟩, ⟨areaIndex (1,3,8),true,(260577/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(299143/500000)⟩, ⟨areaIndex (2,4,5),false,(69253/100000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[57, 76, 85, 91, 40, 39, 65],⟨areaIndex (5,7,8),true,(123389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[10, 2, 80, 83, 102, 101],⟨areaIndex (0,2,7),true,(120431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[11, 3, 81, 84, 15, 28, 98],⟨areaIndex (0,5,7),true,(286033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[12, 4, 82, 85, 17, 91, 27],⟨areaIndex (1,5,7),true,(45301/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[13, 5, 83, 86, 87, 26],⟨areaIndex (2,5,7),true,(85161/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[14, 6, 84, 87, 15, 16],⟨areaIndex (4,5,7),false,(524797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[15, 7, 85, 88, 23, 25, 24],⟨areaIndex (5,7,9),false,(407729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[19, 77, 46, 14, 19],⟨areaIndex (2,5,8),false,(441551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[18, 75, 47, 40, 89, 79, 27],⟨areaIndex (3,8,9),true,(131373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[19, 76, 48, 41, 30, 27],⟨areaIndex (4,8,9),true,(93337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,9, true⟩,[27, 38, 86, 5, 31, 28],⟨areaIndex (4,7,9),true,(15029/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[26, 76, 2, 81, 23, 92],⟨areaIndex (2,3,8),false,(7037/12500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(7037/12500)⟩, ⟨areaIndex (4,7,9),true,(15029/125000)⟩, ⟨areaIndex (4,8,9),true,(93337/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(131373/1000000)⟩, ⟨areaIndex (2,5,8),false,(441551/1000000)⟩, ⟨areaIndex (5,7,9),false,(407729/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(524797/1000000)⟩, ⟨areaIndex (2,5,7),true,(85161/500000)⟩, ⟨areaIndex (1,5,7),true,(45301/125000)⟩,
   ⟨areaIndex (0,5,7),true,(286033/1000000)⟩, ⟨areaIndex (0,2,7),true,(120431/1000000)⟩, ⟨areaIndex (5,7,8),true,(123389/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[27, 77, 3, 82, 35, 22, 33],⟨areaIndex (2,4,8),false,(333413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[28, 78, 4, 83, 96, 33],⟨areaIndex (2,5,8),true,(41229/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[8, 13, 17, 81, 85, 33, 82],⟨areaIndex (3,8,9),true,(131477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[31, 80, 5, 82, 115, 28, 42],⟨areaIndex (0,2,8),true,(30599/100000)⟩⟩,
   .regular ⟨.polynomial 37,[22, 15],⟨areaIndex (2,3,5),true,(367373/500000)⟩⟩, .regular ⟨.polynomial 38,[15, 19, 99],⟨areaIndex (0,2,3),true,(398267/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[16, 111, 94],⟨areaIndex (0,2,9),true,(306431/1000000)⟩⟩, .regular ⟨.polynomial 40,[101, 98, 20],⟨areaIndex (2,3,4),true,(355051/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[102, 26, 20],⟨areaIndex (2,3,8),true,(394079/1000000)⟩⟩, .regular ⟨.polynomial 42,[53, 7, 88],⟨areaIndex (2,4,5),true,(215719/500000)⟩⟩,
   .regular ⟨.polynomial 43,[101, 98, 11],⟨areaIndex (2,4,9),true,(38279/125000)⟩⟩, .regular ⟨.polynomial 44,[18, 99, 51],⟨areaIndex (2,5,9),true,(467061/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(467061/1000000)⟩, ⟨areaIndex (2,4,9),true,(38279/125000)⟩, ⟨areaIndex (2,4,5),true,(215719/500000)⟩,
   ⟨areaIndex (2,3,8),true,(394079/1000000)⟩, ⟨areaIndex (2,3,4),true,(355051/1000000)⟩, ⟨areaIndex (0,2,9),true,(306431/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(398267/1000000)⟩, ⟨areaIndex (2,3,5),true,(367373/500000)⟩, ⟨areaIndex (0,2,8),true,(30599/100000)⟩,
   ⟨areaIndex (3,8,9),true,(131477/1000000)⟩, ⟨areaIndex (2,5,8),true,(41229/200000)⟩, ⟨areaIndex (2,4,8),false,(333413/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[94, 9, 89],⟨areaIndex (3,5,9),true,(317477/1000000)⟩⟩, .regular ⟨.polynomial 46,[92, 15, 90],⟨areaIndex (4,5,9),true,(279337/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[8, 105, 126, 108, 35],⟨areaIndex (0,2,7),true,(31359/250000)⟩⟩, .regular ⟨.polynomial 4,[10, 106, 109, 5, 36],⟨areaIndex (2,5,7),true,(45319/250000)⟩⟩,
   .regular ⟨.polynomial 47,[42, 3, 116, 4, 40],⟨areaIndex (1,5,9),true,(209957/500000)⟩⟩, .regular ⟨.polynomial 7,[117, 94, 0, 99, 44],⟨areaIndex (1,5,8),true,(5789/31250)⟩⟩,
   .regular ⟨.polynomial 8,[13, 95, 6, 100, 45],⟨areaIndex (2,5,8),true,(13551/62500)⟩⟩, .regular ⟨.polynomial 48,[27, 107, 116, 3, 24],⟨areaIndex (1,2,7),true,(12401/100000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 99, 127, 1, 19],⟨areaIndex (0,5,8),true,(36457/250000)⟩⟩, .regular ⟨.polynomial 50,[12, 98, 38, 103, 25],⟨areaIndex (3,8,9),true,(150433/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[17, 127, 9, 7, 115, 31, 51],⟨areaIndex (0,3,7),true,(93461/500000)⟩⟩, .regular ⟨.polynomial 52,[15, 2, 109, 19, 18, 130, 45],⟨areaIndex (0,3,8),true,(53631/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(53631/250000)⟩, ⟨areaIndex (0,3,7),true,(93461/500000)⟩, ⟨areaIndex (3,8,9),true,(150433/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(36457/250000)⟩, ⟨areaIndex (1,2,7),true,(12401/100000)⟩, ⟨areaIndex (2,5,8),true,(13551/62500)⟩,
   ⟨areaIndex (1,5,8),true,(5789/31250)⟩, ⟨areaIndex (1,5,9),true,(209957/500000)⟩, ⟨areaIndex (2,5,7),true,(45319/250000)⟩,
   ⟨areaIndex (0,2,7),true,(31359/250000)⟩, ⟨areaIndex (4,5,9),true,(279337/1000000)⟩, ⟨areaIndex (3,5,9),true,(317477/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 11,[19, 121, 11, 4, 117, 32, 53],⟨areaIndex (1,3,7),true,(196147/1000000)⟩⟩, .regular ⟨.polynomial 53,[33, 118, 122, 20, 8, 119, 95],⟨areaIndex (5,7,9),true,(109139/500000)⟩⟩,
   .regular ⟨.polynomial 15,[138, 108, 133, 21, 22, 112, 99],⟨areaIndex (2,4,8),true,(77513/500000)⟩⟩, .regular ⟨.polynomial 16,[0, 14, 44, 113, 16, 109, 51],⟨areaIndex (4,8,9),true,(11849/100000)⟩⟩,
   .regular ⟨.polynomial 54,[22, 105, 121, 7, 21, 110, 32],⟨areaIndex (0,3,9),true,(89569/500000)⟩⟩, .regular ⟨.polynomial 55,[21, 3, 120, 16, 123, 15, 58],⟨areaIndex (3,4,7),true,(46123/250000)⟩⟩,
   .regular ⟨.polynomial 56,[147, 110, 24, 127, 146, 118, 100],⟨areaIndex (0,7,9),true,(96791/1000000)⟩⟩, .regular ⟨.polynomial 19,[26, 128, 131, 119, 57, 111, 101],⟨areaIndex (5,7,9),true,(237181/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[24, 0, 118, 120, 22, 112, 56],⟨areaIndex (4,7,9),true,(146619/1000000)⟩⟩, .regular ⟨.polynomial 58,[18, 10, 127],⟨areaIndex (0,2,3),true,(202679/500000)⟩⟩,
   .regular ⟨.polynomial 20,[19, 3, 122],⟨areaIndex (0,2,9),true,(315227/1000000)⟩⟩, .regular ⟨.polynomial 21,[11, 14, 117],⟨areaIndex (0,3,5),true,(56669/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(56669/125000)⟩, ⟨areaIndex (0,2,9),true,(315227/1000000)⟩, ⟨areaIndex (0,2,3),true,(202679/500000)⟩,
   ⟨areaIndex (4,7,9),true,(146619/1000000)⟩, ⟨areaIndex (5,7,9),true,(237181/1000000)⟩, ⟨areaIndex (0,7,9),true,(96791/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(46123/250000)⟩, ⟨areaIndex (0,3,9),true,(89569/500000)⟩, ⟨areaIndex (4,8,9),true,(11849/100000)⟩,
   ⟨areaIndex (2,4,8),true,(77513/500000)⟩, ⟨areaIndex (5,7,9),true,(109139/500000)⟩, ⟨areaIndex (1,3,7),true,(196147/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 59,[143, 15, 115],⟨areaIndex (0,4,5),true,(82957/250000)⟩⟩, .regular ⟨.polynomial 22,[17, 12, 131],⟨areaIndex (1,2,3),true,(413157/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[18, 135, 126],⟨areaIndex (1,2,9),true,(31001/100000)⟩⟩, .regular ⟨.polynomial 23,[81, 21, 118],⟨areaIndex (1,4,5),true,(93129/250000)⟩⟩,
   .regular ⟨.polynomial 24,[134, 131, 10],⟨areaIndex (2,3,4),true,(92623/250000)⟩⟩, .regular ⟨.polynomial 25,[14, 22, 120],⟨areaIndex (2,4,5),true,(232421/500000)⟩⟩,
   .regular ⟨.polynomial 26,[133, 130, 9],⟨areaIndex (2,4,9),true,(332619/1000000)⟩⟩, .regular ⟨.polynomial 27,[27, 131, 11],⟨areaIndex (2,5,9),true,(511457/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[126, 22, 121],⟨areaIndex (3,5,9),true,(336433/1000000)⟩⟩, .regular ⟨.polynomial 29,[124, 17, 122],⟨areaIndex (4,5,9),true,(30449/100000)⟩⟩,
   .regular ⟨.polynomial 30,[0],⟨areaIndex (2,5,9),false,(69551/100000)⟩⟩, .regular ⟨.polynomial 30,[3],⟨areaIndex (4,5,9),false,(488543/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(488543/1000000)⟩, ⟨areaIndex (2,5,9),false,(69551/100000)⟩, ⟨areaIndex (4,5,9),true,(30449/100000)⟩,
   ⟨areaIndex (3,5,9),true,(336433/1000000)⟩, ⟨areaIndex (2,5,9),true,(511457/1000000)⟩, ⟨areaIndex (2,4,9),true,(332619/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(232421/500000)⟩, ⟨areaIndex (2,3,4),true,(92623/250000)⟩, ⟨areaIndex (1,4,5),true,(93129/250000)⟩,
   ⟨areaIndex (1,2,9),true,(31001/100000)⟩, ⟨areaIndex (1,2,3),true,(413157/1000000)⟩, ⟨areaIndex (0,4,5),true,(82957/250000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 33,[10],⟨areaIndex (1,2,5),true,(413157/1000000)⟩⟩, .regular ⟨.polynomial 34,[12],⟨areaIndex (0,2,5),true,(82957/250000)⟩⟩,
   .regular ⟨.polynomial 36,[9],⟨areaIndex (2,4,5),false,(157377/250000)⟩⟩, .regular ⟨.polynomial 36,[9],⟨areaIndex (2,3,4),false,(267579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[124, 131, 31, 159, 168, 153, 152],⟨areaIndex (1,3,8),true,(270243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[125, 132, 32, 160, 19, 12, 48],⟨areaIndex (2,3,8),true,(85751/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[126, 133, 33, 161, 39, 145, 38],⟨areaIndex (2,7,8),true,(110621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[127, 134, 34, 162, 20, 12, 11],⟨areaIndex (2,8,9),true,(347853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[125, 144, 153, 36, 172, 22, 27],⟨areaIndex (0,3,7),true,(220569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[126, 145, 154, 37, 157, 52, 12],⟨areaIndex (3,5,7),true,(457679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[127, 146, 155, 38, 5, 4, 36],⟨areaIndex (3,7,8),true,(222611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[128, 147, 156, 39, 19, 17, 13],⟨areaIndex (4,5,7),true,(345893/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(345893/1000000)⟩, ⟨areaIndex (3,7,8),true,(222611/1000000)⟩, ⟨areaIndex (3,5,7),true,(457679/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(220569/1000000)⟩, ⟨areaIndex (2,8,9),true,(347853/1000000)⟩, ⟨areaIndex (2,7,8),true,(110621/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(85751/200000)⟩, ⟨areaIndex (1,3,8),true,(270243/1000000)⟩, ⟨areaIndex (2,3,4),false,(267579/500000)⟩,
   ⟨areaIndex (2,4,5),false,(157377/250000)⟩, ⟨areaIndex (0,2,5),true,(82957/250000)⟩, ⟨areaIndex (1,2,5),true,(413157/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[129, 148, 157, 40, 42, 41, 137],⟨areaIndex (5,7,8),true,(13217/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[9, 31, 152, 155, 27, 173],⟨areaIndex (0,2,7),true,(28293/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[10, 32, 153, 156, 12, 26, 25],⟨areaIndex (0,5,7),true,(176473/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[11, 33, 154, 157, 14, 163, 23],⟨areaIndex (1,5,7),true,(427259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[12, 34, 155, 158, 59, 22],⟨areaIndex (2,5,7),true,(13029/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[13, 35, 156, 159, 89, 151],⟨areaIndex (3,5,7),false,(575601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[14, 36, 157, 160, 19, 21, 20],⟨areaIndex (5,7,9),false,(342399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[91, 9, 2, 161, 91],⟨areaIndex (2,5,7),false,(356321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[92, 10, 3, 162, 27, 154],⟨areaIndex (3,4,7),true,(24561/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[93, 151, 50, 15, 162, 24],⟨areaIndex (3,8,9),true,(168573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,3, false⟩,[70, 11, 15, 164, 140, 17],⟨areaIndex (1,3,7),false,(367933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[20, 150, 52, 44, 20],⟨areaIndex (2,5,8),false,(190741/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(190741/500000)⟩, ⟨areaIndex (1,3,7),false,(367933/1000000)⟩, ⟨areaIndex (3,8,9),true,(168573/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(24561/125000)⟩, ⟨areaIndex (2,5,7),false,(356321/1000000)⟩, ⟨areaIndex (5,7,9),false,(342399/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(575601/1000000)⟩, ⟨areaIndex (2,5,7),true,(13029/62500)⟩, ⟨areaIndex (1,5,7),true,(427259/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(176473/500000)⟩, ⟨areaIndex (0,2,7),true,(28293/200000)⟩, ⟨areaIndex (5,7,8),true,(13217/100000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[21, 151, 53, 45, 29, 26],⟨areaIndex (4,8,9),true,(31031/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,1,2, false⟩,[26, 41, 161, 8, 24, 34],⟨areaIndex (1,2,7),true,(148163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,9, true⟩,[27, 42, 162, 9, 31, 28],⟨areaIndex (4,7,9),true,(154143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[9, 14, 16, 157, 175, 11],⟨areaIndex (1,5,8),true,(208391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[103, 153, 6, 158, 38, 27, 37],⟨areaIndex (1,2,8),true,(90587/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[104, 154, 7, 159, 36, 26, 34],⟨areaIndex (2,4,8),false,(275523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[105, 155, 8, 160, 73, 34],⟨areaIndex (2,5,8),true,(112413/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[31, 156, 6, 158, 191, 29, 44],⟨areaIndex (0,2,8),true,(84309/250000)⟩⟩,
   .regular ⟨.polynomial 38,[18, 23, 174],⟨areaIndex (0,2,3),true,(227517/500000)⟩⟩, .regular ⟨.polynomial 39,[19, 50, 169],⟨areaIndex (0,2,9),true,(41407/125000)⟩⟩,
   .regular ⟨.polynomial 61,[8, 179, 170],⟨areaIndex (1,2,9),true,(334163/1000000)⟩⟩, .regular ⟨.polynomial 62,[125, 7, 162],⟨areaIndex (1,4,5),true,(395659/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(395659/1000000)⟩, ⟨areaIndex (1,2,9),true,(334163/1000000)⟩, ⟨areaIndex (0,2,9),true,(41407/125000)⟩,
   ⟨areaIndex (0,2,3),true,(227517/500000)⟩, ⟨areaIndex (0,2,8),true,(84309/250000)⟩, ⟨areaIndex (2,5,8),true,(112413/500000)⟩,
   ⟨areaIndex (2,4,8),false,(275523/1000000)⟩, ⟨areaIndex (1,2,8),true,(90587/250000)⟩, ⟨areaIndex (1,5,8),true,(208391/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(154143/1000000)⟩, ⟨areaIndex (1,2,7),true,(148163/1000000)⟩, ⟨areaIndex (4,8,9),true,(31031/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 40,[178, 175, 15],⟨areaIndex (2,3,4),true,(47811/125000)⟩⟩, .regular ⟨.polynomial 63,[179, 20, 27],⟨areaIndex (2,3,5),true,(759143/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[59, 7, 165],⟨areaIndex (2,4,5),true,(118213/250000)⟩⟩, .regular ⟨.polynomial 43,[178, 175, 12],⟨areaIndex (2,4,9),true,(340143/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[23, 176, 56],⟨areaIndex (2,5,9),true,(107729/200000)⟩⟩, .regular ⟨.polynomial 45,[171, 19, 166],⟨areaIndex (3,5,9),true,(354573/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[169, 17, 167],⟨areaIndex (4,5,9),true,(77531/250000)⟩⟩, .regular ⟨.polynomial 4,[5, 182, 185, 4, 39],⟨areaIndex (2,5,7),true,(13381/62500)⟩⟩,
   .regular ⟨.polynomial 64,[43, 1, 8, 3, 41],⟨areaIndex (1,5,9),true,(542089/1000000)⟩⟩, .regular ⟨.polynomial 8,[7, 170, 4, 175, 120],⟨areaIndex (2,5,8),true,(58533/250000)⟩⟩,
   .regular ⟨.polynomial 65,[31, 182, 63, 2, 27],⟨areaIndex (0,2,7),true,(78193/500000)⟩⟩, .regular ⟨.polynomial 48,[31, 183, 192, 3, 28],⟨areaIndex (1,2,7),true,(871/5000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(871/5000)⟩, ⟨areaIndex (0,2,7),true,(78193/500000)⟩, ⟨areaIndex (2,5,8),true,(58533/250000)⟩,
   ⟨areaIndex (1,5,9),true,(542089/1000000)⟩, ⟨areaIndex (2,5,7),true,(13381/62500)⟩, ⟨areaIndex (4,5,9),true,(77531/250000)⟩,
   ⟨areaIndex (3,5,9),true,(354573/1000000)⟩, ⟨areaIndex (2,5,9),true,(107729/200000)⟩, ⟨areaIndex (2,4,9),true,(340143/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(118213/250000)⟩, ⟨areaIndex (2,3,5),true,(759143/1000000)⟩, ⟨areaIndex (2,3,4),true,(47811/125000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 66,[25, 29, 193, 38, 32],⟨areaIndex (3,7,9),false,(39047/200000)⟩⟩, .regular ⟨.polynomial 49,[17, 176, 204, 3, 19],⟨areaIndex (0,5,8),true,(192859/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[12, 67, 8, 3, 191, 35, 51],⟨areaIndex (0,3,7),true,(116283/500000)⟩⟩, .regular ⟨.polynomial 52,[14, 1, 185, 19, 13, 206, 48],⟨areaIndex (0,3,8),true,(279153/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[14, 197, 10, 4, 193, 36, 53],⟨areaIndex (1,3,7),true,(247447/1000000)⟩⟩, .regular ⟨.polynomial 67,[16, 25, 187, 24, 15, 143, 50],⟨areaIndex (1,3,8),true,(293829/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[38, 195, 199, 16, 9, 196, 172],⟨areaIndex (5,7,9),true,(124349/500000)⟩⟩, .regular ⟨.polynomial 53,[39, 196, 200, 17, 10, 197, 36],⟨areaIndex (1,2,3),true,(11737/25000)⟩⟩,
   .regular ⟨.polynomial 68,[44, 197, 1, 19, 13, 198, 128],⟨areaIndex (4,7,9),true,(86071/500000)⟩⟩, .regular ⟨.polynomial 12,[187, 17, 182, 20, 15, 78, 54],⟨areaIndex (3,8,9),true,(48519/250000)⟩⟩,
   .regular ⟨.polynomial 69,[192, 10, 22, 200, 206, 197, 38],⟨areaIndex (1,3,4),true,(307137/1000000)⟩⟩, .regular ⟨.polynomial 15,[219, 189, 214, 21, 27, 193, 180],⟨areaIndex (2,4,8),true,(160977/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(160977/1000000)⟩, ⟨areaIndex (1,3,4),true,(307137/1000000)⟩, ⟨areaIndex (3,8,9),true,(48519/250000)⟩,
   ⟨areaIndex (4,7,9),true,(86071/500000)⟩, ⟨areaIndex (1,2,3),true,(11737/25000)⟩, ⟨areaIndex (5,7,9),true,(124349/500000)⟩,
   ⟨areaIndex (1,3,8),true,(293829/1000000)⟩, ⟨areaIndex (1,3,7),true,(247447/1000000)⟩, ⟨areaIndex (0,3,8),true,(279153/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(116283/500000)⟩, ⟨areaIndex (0,5,8),true,(192859/1000000)⟩, ⟨areaIndex (3,7,9),false,(39047/200000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 16,[0, 18, 52, 194, 20, 190, 132],⟨areaIndex (4,8,9),true,(66737/500000)⟩⟩, .regular ⟨.polynomial 70,[28, 188, 23, 216, 59, 193, 182],⟨areaIndex (2,4,8),true,(41339/250000)⟩⟩,
   .regular ⟨.polynomial 54,[29, 187, 203, 12, 28, 192, 38],⟨areaIndex (0,3,9),true,(119351/500000)⟩⟩, .regular ⟨.polynomial 71,[7, 188, 204, 35, 28, 193, 39],⟨areaIndex (1,3,9),true,(246719/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[27, 9, 203, 22, 206, 21, 65],⟨areaIndex (3,4,7),true,(14103/62500)⟩⟩, .regular ⟨.polynomial 56,[230, 193, 32, 210, 229, 201, 183],⟨areaIndex (0,7,9),true,(104959/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[28, 211, 214, 202, 65, 194, 184],⟨areaIndex (5,7,9),true,(63999/250000)⟩⟩, .regular ⟨.polynomial 58,[20, 16, 209],⟨areaIndex (0,2,3),true,(15061/31250)⟩⟩,
   .regular ⟨.polynomial 20,[21, 2, 204],⟨areaIndex (0,2,9),true,(70869/200000)⟩⟩, .regular ⟨.polynomial 21,[17, 19, 199],⟨areaIndex (0,3,5),true,(141253/250000)⟩⟩,
   .regular ⟨.polynomial 59,[225, 20, 197],⟨areaIndex (0,4,5),true,(378859/1000000)⟩⟩, .regular ⟨.polynomial 22,[23, 18, 213],⟨areaIndex (1,2,3),true,(514647/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(514647/1000000)⟩, ⟨areaIndex (0,4,5),true,(378859/1000000)⟩, ⟨areaIndex (0,3,5),true,(141253/250000)⟩,
   ⟨areaIndex (0,2,9),true,(70869/200000)⟩, ⟨areaIndex (0,2,3),true,(15061/31250)⟩, ⟨areaIndex (5,7,9),true,(63999/250000)⟩,
   ⟨areaIndex (0,7,9),true,(104959/1000000)⟩, ⟨areaIndex (3,4,7),true,(14103/62500)⟩, ⟨areaIndex (1,3,9),true,(246719/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(119351/500000)⟩, ⟨areaIndex (2,4,8),true,(41339/250000)⟩, ⟨areaIndex (4,8,9),true,(66737/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 60,[24, 217, 208],⟨areaIndex (1,2,9),true,(1801/5000)⟩⟩, .regular ⟨.polynomial 24,[215, 212, 8],⟨areaIndex (2,3,4),true,(6432/15625)⟩⟩,
   .regular ⟨.polynomial 72,[216, 30, 64],⟨areaIndex (2,3,5),true,(30591/40000)⟩⟩, .regular ⟨.polynomial 25,[13, 29, 202],⟨areaIndex (2,4,5),true,(61561/125000)⟩⟩,
   .regular ⟨.polynomial 26,[215, 212, 19],⟨areaIndex (2,4,9),true,(179071/500000)⟩⟩, .regular ⟨.polynomial 27,[33, 213, 10],⟨areaIndex (2,5,9),true,(140773/250000)⟩⟩,
   .regular ⟨.polynomial 73,[60, 29, 11],⟨areaIndex (3,5,9),false,(12871/25000)⟩⟩, .regular ⟨.polynomial 28,[209, 21, 204],⟨areaIndex (3,5,9),true,(95019/250000)⟩⟩,
   .regular ⟨.polynomial 29,[207, 19, 205],⟨areaIndex (4,5,9),true,(159737/500000)⟩⟩, .regular ⟨.polynomial 30,[0],⟨areaIndex (2,5,9),false,(340263/500000)⟩⟩,
   .regular ⟨.polynomial 32,[2],⟨areaIndex (3,4,5),false,(228419/1000000)⟩⟩, .regular ⟨.polynomial 33,[11],⟨areaIndex (1,2,5),true,(514647/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(514647/1000000)⟩, ⟨areaIndex (3,4,5),false,(228419/1000000)⟩, ⟨areaIndex (2,5,9),false,(340263/500000)⟩,
   ⟨areaIndex (4,5,9),true,(159737/500000)⟩, ⟨areaIndex (3,5,9),true,(95019/250000)⟩, ⟨areaIndex (3,5,9),false,(12871/25000)⟩,
   ⟨areaIndex (2,5,9),true,(140773/250000)⟩, ⟨areaIndex (2,4,9),true,(179071/500000)⟩, ⟨areaIndex (2,4,5),true,(61561/125000)⟩,
   ⟨areaIndex (2,3,5),true,(30591/40000)⟩, ⟨areaIndex (2,3,4),true,(6432/15625)⟩, ⟨areaIndex (1,2,9),true,(1801/5000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 34,[13],⟨areaIndex (0,2,5),true,(378859/1000000)⟩⟩, .regular ⟨.polynomial 36,[11],⟨areaIndex (2,4,5),false,(9193/15625)⟩⟩,
   .regular ⟨.polynomial 36,[10],⟨areaIndex (2,3,4),false,(63439/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[207, 214, 37, 242, 19, 13, 12],⟨areaIndex (2,3,8),true,(23673/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[208, 215, 38, 243, 41, 227, 44],⟨areaIndex (2,7,8),true,(11993/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[209, 216, 39, 244, 20, 12, 11],⟨areaIndex (2,8,9),true,(385967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[208, 232, 37, 42, 180, 28, 222],⟨areaIndex (4,7,8),true,(60441/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[208, 227, 236, 43, 255, 23, 28],⟨areaIndex (0,3,7),true,(25537/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[209, 228, 237, 44, 240, 17, 12],⟨areaIndex (3,5,7),true,(490941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[210, 229, 238, 45, 39, 5, 35],⟨areaIndex (3,7,8),true,(26281/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[211, 230, 239, 46, 58, 18, 13],⟨areaIndex (4,5,7),true,(364651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[212, 231, 240, 47, 67, 49, 220],⟨areaIndex (5,7,8),true,(27901/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(27901/200000)⟩, ⟨areaIndex (4,5,7),true,(364651/1000000)⟩, ⟨areaIndex (3,7,8),true,(26281/100000)⟩,
   ⟨areaIndex (3,5,7),true,(490941/1000000)⟩, ⟨areaIndex (0,3,7),true,(25537/100000)⟩, ⟨areaIndex (4,7,8),true,(60441/500000)⟩,
   ⟨areaIndex (2,8,9),true,(385967/1000000)⟩, ⟨areaIndex (2,7,8),true,(11993/100000)⟩, ⟨areaIndex (2,3,8),true,(23673/50000)⟩,
   ⟨areaIndex (2,3,4),false,(63439/125000)⟩, ⟨areaIndex (2,4,5),false,(9193/15625)⟩, ⟨areaIndex (0,2,5),true,(378859/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[9, 31, 235, 238, 261, 260, 259],⟨areaIndex (0,1,7),true,(117537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[10, 32, 236, 239, 12, 27, 26],⟨areaIndex (0,5,7),true,(41297/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,3, false⟩,[11, 33, 237, 240, 216, 39],⟨areaIndex (1,3,7),false,(176597/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[12, 34, 238, 241, 24, 23],⟨areaIndex (2,5,7),true,(230389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[13, 35, 239, 242, 13],⟨areaIndex (3,4,7),false,(40189/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[14, 36, 240, 243, 173, 235],⟨areaIndex (3,5,7),false,(557549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[15, 37, 241, 244, 16, 19],⟨areaIndex (4,5,7),false,(207291/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[16, 38, 242, 245, 21, 23, 22],⟨areaIndex (5,7,9),false,(18933/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[176, 11, 4, 246, 30, 238],⟨areaIndex (3,4,7),true,(7261/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[177, 235, 59, 17, 246, 25],⟨areaIndex (3,8,9),true,(103969/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[20, 233, 60, 44, 20],⟨areaIndex (2,5,8),false,(82499/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[21, 234, 61, 45, 30, 26],⟨areaIndex (4,8,9),true,(146399/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(146399/1000000)⟩, ⟨areaIndex (2,5,8),false,(82499/250000)⟩, ⟨areaIndex (3,8,9),true,(103969/500000)⟩,
   ⟨areaIndex (3,4,7),true,(7261/31250)⟩, ⟨areaIndex (5,7,9),false,(18933/62500)⟩, ⟨areaIndex (4,5,7),false,(207291/500000)⟩,
   ⟨areaIndex (3,5,7),false,(557549/1000000)⟩, ⟨areaIndex (3,4,7),false,(40189/125000)⟩, ⟨areaIndex (2,5,7),true,(230389/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(176597/500000)⟩, ⟨areaIndex (0,5,7),true,(41297/100000)⟩, ⟨areaIndex (0,1,7),true,(117537/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,1,2, false⟩,[26, 41, 244, 8, 24, 35],⟨areaIndex (1,2,7),true,(7691/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,9, true⟩,[27, 42, 245, 9, 32, 28],⟨areaIndex (4,7,9),true,(89191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[8, 14, 16, 240, 274, 272, 13],⟨areaIndex (0,1,8),true,(14903/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,3, true⟩,[9, 15, 17, 241, 232, 19],⟨areaIndex (0,3,8),false,(92863/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, true⟩,[10, 16, 18, 242, 227, 226, 257],⟨areaIndex (1,8,9),false,(665193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[11, 17, 19, 243, 39, 27, 252],⟨areaIndex (2,4,8),false,(224491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,7, false⟩,[12, 18, 20, 244, 12],⟨areaIndex (3,7,8),false,(81261/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[36, 240, 9, 245, 47, 30, 46],⟨areaIndex (0,2,8),true,(12103/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[37, 241, 10, 246, 44, 32, 43],⟨areaIndex (1,2,8),true,(225239/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[38, 242, 11, 247, 42, 39],⟨areaIndex (2,5,8),true,(29983/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[15, 22, 27, 245, 47, 20],⟨areaIndex (0,5,8),true,(110061/500000)⟩⟩, .regular ⟨.polynomial 74,[67, 0, 249],⟨areaIndex (0,3,5),true,(23691/40000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(23691/40000)⟩, ⟨areaIndex (0,5,8),true,(110061/500000)⟩, ⟨areaIndex (2,5,8),true,(29983/125000)⟩,
   ⟨areaIndex (1,2,8),true,(225239/500000)⟩, ⟨areaIndex (0,2,8),true,(12103/31250)⟩, ⟨areaIndex (3,7,8),false,(81261/250000)⟩,
   ⟨areaIndex (2,4,8),false,(224491/1000000)⟩, ⟨areaIndex (1,8,9),false,(665193/1000000)⟩, ⟨areaIndex (0,3,8),false,(92863/200000)⟩,
   ⟨areaIndex (0,1,8),true,(14903/125000)⟩, ⟨areaIndex (4,7,9),true,(89191/500000)⟩, ⟨areaIndex (1,2,7),true,(7691/40000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 75,[275, 1, 247],⟨areaIndex (0,4,5),true,(203061/500000)⟩⟩, .regular ⟨.polynomial 76,[12, 68, 263],⟨areaIndex (1,2,3),true,(266361/500000)⟩⟩,
   .regular ⟨.polynomial 61,[13, 267, 258],⟨areaIndex (1,2,9),true,(15131/40000)⟩⟩, .regular ⟨.polynomial 40,[265, 262, 18],⟨areaIndex (2,3,4),true,(26147/62500)⟩⟩,
   .regular ⟨.polynomial 63,[266, 24, 31],⟨areaIndex (2,3,5),true,(81433/100000)⟩⟩, .regular ⟨.polynomial 41,[267, 36, 31],⟨areaIndex (2,3,8),true,(23787/50000)⟩⟩,
   .regular ⟨.polynomial 42,[64, 8, 253],⟨areaIndex (2,4,5),true,(24911/50000)⟩⟩, .regular ⟨.polynomial 43,[266, 263, 17],⟨areaIndex (2,4,9),true,(182191/500000)⟩⟩,
   .regular ⟨.polynomial 44,[28, 264, 61],⟨areaIndex (2,5,9),true,(115877/200000)⟩⟩, .regular ⟨.polynomial 77,[259, 35, 33],⟨areaIndex (3,5,7),true,(99063/200000)⟩⟩,
   .regular ⟨.polynomial 45,[260, 24, 255],⟨areaIndex (3,5,9),true,(196969/500000)⟩⟩, .regular ⟨.polynomial 46,[258, 23, 256],⟨areaIndex (4,5,9),true,(332399/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(332399/1000000)⟩, ⟨areaIndex (3,5,9),true,(196969/500000)⟩, ⟨areaIndex (3,5,7),true,(99063/200000)⟩,
   ⟨areaIndex (2,5,9),true,(115877/200000)⟩, ⟨areaIndex (2,4,9),true,(182191/500000)⟩, ⟨areaIndex (2,4,5),true,(24911/50000)⟩,
   ⟨areaIndex (2,3,8),true,(23787/50000)⟩, ⟨areaIndex (2,3,5),true,(81433/100000)⟩, ⟨areaIndex (2,3,4),true,(26147/62500)⟩,
   ⟨areaIndex (1,2,9),true,(15131/40000)⟩, ⟨areaIndex (1,2,3),true,(266361/500000)⟩, ⟨areaIndex (0,4,5),true,(203061/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 78,[297, 68, 296, 9, 250],⟨areaIndex (0,1,9),true,(141689/1000000)⟩⟩, .regular ⟨.polynomial 79,[49, 5, 10, 6, 51],⟨areaIndex (1,2,4),true,(276251/500000)⟩⟩,
   .regular ⟨.polynomial 4,[9, 273, 276, 7, 47],⟨areaIndex (2,5,7),true,(6013/25000)⟩⟩, .regular ⟨.polynomial 80,[1, 262, 225, 8, 21],⟨areaIndex (1,4,5),true,(438097/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[298, 11, 16, 52, 252],⟨areaIndex (0,2,5),true,(24023/62500)⟩⟩, .regular ⟨.polynomial 82,[0, 271, 16, 12, 51],⟨areaIndex (0,3,5),true,(38929/62500)⟩⟩,
   .regular ⟨.polynomial 83,[1, 6, 17, 9, 52],⟨areaIndex (0,5,9),true,(617087/1000000)⟩⟩, .regular ⟨.polynomial 84,[55, 44, 3, 4, 53],⟨areaIndex (1,5,7),true,(99613/200000)⟩⟩,
   .regular ⟨.polynomial 64,[56, 8, 4, 11, 54],⟨areaIndex (1,5,9),true,(361089/500000)⟩⟩, .regular ⟨.polynomial 8,[16, 266, 12, 271, 62],⟨areaIndex (2,5,8),true,(125879/500000)⟩⟩,
   .regular ⟨.polynomial 48,[2, 278, 287, 7, 38],⟨areaIndex (1,2,7),true,(56687/250000)⟩⟩, .regular ⟨.polynomial 66,[3, 271, 288, 13, 39],⟨areaIndex (1,3,7),true,(304971/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(304971/1000000)⟩, ⟨areaIndex (1,2,7),true,(56687/250000)⟩, ⟨areaIndex (2,5,8),true,(125879/500000)⟩,
   ⟨areaIndex (1,5,9),true,(361089/500000)⟩, ⟨areaIndex (1,5,7),true,(99613/200000)⟩, ⟨areaIndex (0,5,9),true,(617087/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(38929/62500)⟩, ⟨areaIndex (0,2,5),true,(24023/62500)⟩, ⟨areaIndex (1,4,5),true,(438097/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(6013/25000)⟩, ⟨areaIndex (1,2,4),true,(276251/500000)⟩, ⟨areaIndex (0,1,9),true,(141689/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 85,[286, 49, 283, 14, 43],⟨areaIndex (2,5,7),true,(15547/62500)⟩⟩, .regular ⟨.polynomial 86,[29, 277, 300, 19, 31],⟨areaIndex (0,3,8),true,(35753/100000)⟩⟩,
   .regular ⟨.polynomial 86,[30, 278, 301, 20, 34],⟨areaIndex (2,4,8),true,(172861/1000000)⟩⟩, .regular ⟨.polynomial 49,[31, 274, 302, 5, 33],⟨areaIndex (0,5,8),true,(264741/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[31, 275, 238, 6, 34],⟨areaIndex (1,5,8),true,(292337/1000000)⟩⟩, .regular ⟨.polynomial 50,[23, 274, 59, 279, 42],⟨areaIndex (3,8,9),true,(242847/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[9, 286, 295, 21, 46],⟨areaIndex (1,2,9),true,(12487/31250)⟩⟩, .regular ⟨.polynomial 89,[10, 279, 296, 20, 47],⟨areaIndex (1,3,9),true,(342651/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[294, 314, 8, 15, 9, 14, 270],⟨areaIndex (0,5,7),true,(413239/1000000)⟩⟩, .regular ⟨.polynomial 91,[31, 5, 28, 42, 69, 7, 269],⟨areaIndex (0,2,8),true,(426363/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[30, 6, 288, 0, 29, 309, 68],⟨areaIndex (0,3,8),true,(9609/25000)⟩⟩, .regular ⟨.polynomial 11,[30, 300, 24, 12, 296, 15, 56],⟨areaIndex (2,5,9),true,(598473/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(598473/1000000)⟩, ⟨areaIndex (0,3,8),true,(9609/25000)⟩, ⟨areaIndex (0,2,8),true,(426363/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(413239/1000000)⟩, ⟨areaIndex (1,3,9),true,(342651/1000000)⟩, ⟨areaIndex (1,2,9),true,(12487/31250)⟩,
   ⟨areaIndex (3,8,9),true,(242847/1000000)⟩, ⟨areaIndex (1,5,8),true,(292337/1000000)⟩, ⟨areaIndex (0,5,8),true,(264741/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(172861/1000000)⟩, ⟨areaIndex (0,3,8),true,(35753/100000)⟩, ⟨areaIndex (2,5,7),true,(15547/62500)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 11,[31, 301, 25, 13, 297, 16, 74],⟨areaIndex (1,3,7),true,(19413/62500)⟩⟩, .regular ⟨.polynomial 67,[33, 8, 291, 40, 32, 247, 71],⟨areaIndex (1,3,8),true,(409549/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[63, 41, 13, 248, 297, 9, 72],⟨areaIndex (1,7,8),true,(22829/62500)⟩⟩, .regular ⟨.polynomial 93,[27, 42, 3, 249, 31, 10, 73],⟨areaIndex (1,8,9),true,(265723/500000)⟩⟩,
   .regular ⟨.polynomial 94,[34, 27, 5, 9, 6, 8, 47],⟨areaIndex (0,2,3),true,(551847/1000000)⟩⟩, .regular ⟨.polynomial 95,[64, 302, 306, 0, 28, 303, 279],⟨areaIndex (0,7,9),true,(58349/500000)⟩⟩,
   .regular ⟨.polynomial 96,[9, 303, 0, 37, 23, 304, 58],⟨areaIndex (0,2,3),true,(31501/50000)⟩⟩, .regular ⟨.polynomial 53,[23, 304, 308, 38, 22, 305, 281],⟨areaIndex (5,7,9),true,(146369/500000)⟩⟩,
   .regular ⟨.polynomial 53,[60, 282, 24, 305, 23, 306, 309],⟨areaIndex (2,3,5),false,(885151/1000000)⟩⟩, .regular ⟨.polynomial 53,[61, 283, 25, 306, 310, 40, 307],⟨areaIndex (1,5,9),false,(792999/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[7, 307, 6, 308, 311, 40, 284],⟨areaIndex (7,8,9),true,(19747/100000)⟩⟩, .regular ⟨.polynomial 98,[329, 39, 28, 33, 34, 40, 1],⟨areaIndex (0,2,4),true,(140423/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(140423/250000)⟩, ⟨areaIndex (7,8,9),true,(19747/100000)⟩, ⟨areaIndex (1,5,9),false,(792999/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(885151/1000000)⟩, ⟨areaIndex (5,7,9),true,(146369/500000)⟩, ⟨areaIndex (0,2,3),true,(31501/50000)⟩,
   ⟨areaIndex (0,7,9),true,(58349/500000)⟩, ⟨areaIndex (0,2,3),true,(551847/1000000)⟩, ⟨areaIndex (1,8,9),true,(265723/500000)⟩,
   ⟨areaIndex (1,7,8),true,(22829/62500)⟩, ⟨areaIndex (1,3,8),true,(409549/1000000)⟩, ⟨areaIndex (1,3,7),true,(19413/62500)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 99,[1, 44, 18, 307, 296, 21, 53],⟨areaIndex (2,4,9),true,(46637/125000)⟩⟩, .regular ⟨.polynomial 100,[331, 79, 30, 52, 36, 27, 3],⟨areaIndex (0,2,8),true,(88159/200000)⟩⟩,
   .regular ⟨.polynomial 15,[2, 300, 325, 45, 0, 304, 291],⟨areaIndex (2,4,8),true,(97161/500000)⟩⟩, .regular ⟨.polynomial 101,[57, 287, 37, 301, 54, 305, 46],⟨areaIndex (1,4,8),false,(158389/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 41, 82, 306, 3, 302, 7],⟨areaIndex (4,8,9),true,(33247/200000)⟩⟩, .regular ⟨.polynomial 102,[7, 58, 9, 15, 318, 303, 23],⟨areaIndex (1,5,7),false,(106421/200000)⟩⟩,
   .regular ⟨.polynomial 102,[34, 24, 10, 16, 319, 304, 59],⟨areaIndex (1,5,9),true,(767567/1000000)⟩⟩, .regular ⟨.polynomial 103,[340, 302, 91, 330, 337, 4, 3],⟨areaIndex (0,2,5),true,(94177/200000)⟩⟩,
   .regular ⟨.polynomial 104,[338, 3, 1, 331, 43, 303, 295],⟨areaIndex (1,4,8),true,(115031/1000000)⟩⟩, .regular ⟨.polynomial 70,[14, 304, 52, 332, 1, 309, 298],⟨areaIndex (2,4,8),true,(12803/62500)⟩⟩,
   .regular ⟨.polynomial 105,[320, 1, 21, 0, 35, 310, 296],⟨areaIndex (4,7,8),true,(73807/500000)⟩⟩, .regular ⟨.polynomial 106,[5, 65, 34, 2, 36, 306, 0],⟨areaIndex (1,2,5),false,(118131/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,5),false,(118131/250000)⟩, ⟨areaIndex (4,7,8),true,(73807/500000)⟩, ⟨areaIndex (2,4,8),true,(12803/62500)⟩,
   ⟨areaIndex (1,4,8),true,(115031/1000000)⟩, ⟨areaIndex (0,2,5),true,(94177/200000)⟩, ⟨areaIndex (1,5,9),true,(767567/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(106421/200000)⟩, ⟨areaIndex (4,8,9),true,(33247/200000)⟩, ⟨areaIndex (1,4,8),false,(158389/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(97161/500000)⟩, ⟨areaIndex (0,2,8),true,(88159/200000)⟩, ⟨areaIndex (2,4,9),true,(46637/125000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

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
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  exact false_of_endpoints (l := 96) (u := 0)
    (index := areaIndex (1,2,5)) (low := (514647/1000000))
    (high := (118131/250000)) hb24
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpppmStage0
