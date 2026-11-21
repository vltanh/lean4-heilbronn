module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpppmmmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmmmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(685773/1000000)), ((21139/200000),(525829/1000000)), ((461443/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(71087/125000)), ((43409/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((62601/250000),(721977/1000000)), ((212863/1000000),(653901/1000000)), ((285397/1000000),(907/1000)), ((10213/20000),(907/1000)), ((71/100),(1)), ((119863/1000000),(576529/1000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) false,
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (3,5,7) true, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(93076204749/125000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (3,4,5),false,(115243523/200000000)⟩, ⟨areaIndex (2,3,5),false,(957085801/1000000000)⟩, ⟨areaIndex (2,3,4),false,(215305109/250000000)⟩,
   ⟨areaIndex (1,5,9),false,(191048246531/200000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,4),false,(844074144697/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(880801634979/1000000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(668978267/1600000000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(679294959/1600000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (93076204749/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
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
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (115243523/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (957085801/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (215305109/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (191048246531/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (844074144697/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (880801634979/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (668978267/1600000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (679294959/1600000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,0,3,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 7 1 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 7 1 3 4 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 4 7 2 3 5 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,4,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,3,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,4,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def terms19 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[(3,4,7),(3,4,5)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(3,5,7)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 7) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[(1,3,4),(0,1,3)]), ((-20164/15625),[(1,3,4)]), ((20164/15625),[(0,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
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
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms27 : SignedPoly := [((1),[(1,3,4),(3,4,9)]), ((-20164/15625),[(1,3,4)]), ((-20164/15625),[(1,4,9)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 1)
        (c := 2) (d := 9) (e := 3) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms28 : SignedPoly := [((-1),[(2,5,9),(2,4,5)]), ((1156/625),[(2,5,9)]), ((-1156/625),[(2,4,9)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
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
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,1,3) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,2,4) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,3,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (0,4,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (0,5,9) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (0,8,9) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (1,2,4) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,2,8) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,3,8) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,8,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (2,4,5) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,5,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (3,4,9) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨3,1,4,8,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 2 5 0 3 4 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 3 7 0 1 4 5

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 3 8 0 4 5 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 3 8 2 4 5 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 4 8 0 3 5 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 4 8 2 3 5 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,3,4,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,4,7,9)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (1,2,4,7)

def clause55 : Clause := [(relation55.index facts true).getD []]

def terms56 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation57 : Relation := .fan (3,4,5) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 1 7 0 3 4 5

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 1 7 2 3 4 9

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (1,7,8,9)

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (3,4,5,8)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (2,5,8) 7

def clause66 : Clause := [(relation66.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   clause19_holds S hbox hs,
   clause20_holds S hbox hs,
   clause21_holds S hbox hs,
   clause22_holds S hbox hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   clause56_holds S hs,
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 42, 24],⟨areaIndex (1,3,8),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 0,[11, 45, 25],⟨areaIndex (1,4,8),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 1,[53, 45, 50, 49, 9],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 2,[50, 42, 48, 45, 2],⟨areaIndex (1,4,7),true,(25833/250000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 27, 51, 38, 9],⟨areaIndex (1,3,9),true,(107721/1000000)⟩⟩, .regular ⟨.polynomial 4,[51, 28, 0, 31, 15],⟨areaIndex (3,5,9),true,(166057/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[42, 28, 41, 30, 9],⟨areaIndex (2,3,8),true,(112511/1000000)⟩⟩, .regular ⟨.polynomial 6,[74, 33, 65, 54, 22],⟨areaIndex (1,4,5),true,(4431/40000)⟩⟩,
   .regular ⟨.polynomial 7,[55, 27, 49, 32, 10],⟨areaIndex (1,4,8),true,(130387/1000000)⟩⟩, .regular ⟨.polynomial 8,[67, 3, 64, 35, 9],⟨areaIndex (0,3,5),true,(125279/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[43, 4, 39, 36, 14],⟨areaIndex (4,5,9),true,(64869/500000)⟩⟩, .regular ⟨.polynomial 10,[55, 30, 48, 35, 9],⟨areaIndex (3,8,9),true,(19871/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(19871/200000)⟩, ⟨areaIndex (4,5,9),true,(64869/500000)⟩, ⟨areaIndex (0,3,5),true,(125279/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(130387/1000000)⟩, ⟨areaIndex (1,4,5),true,(4431/40000)⟩, ⟨areaIndex (2,3,8),true,(112511/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(166057/1000000)⟩, ⟨areaIndex (1,3,9),true,(107721/1000000)⟩, ⟨areaIndex (1,4,7),true,(25833/250000)⟩,
   ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (1,4,8),false,(104461/200000)⟩, ⟨areaIndex (1,3,8),false,(141661/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[46, 1, 41, 35, 13],⟨areaIndex (2,4,9),true,(22087/200000)⟩⟩, .regular ⟨.polynomial 12,[60, 69, 39, 78, 5, 74, 22],⟨areaIndex (0,4,7),true,(101791/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[61, 42, 37, 64, 9, 46, 21],⟨areaIndex (2,3,7),true,(22477/200000)⟩⟩, .regular ⟨.polynomial 14,[9, 47, 44, 40, 49, 36, 19],⟨areaIndex (4,7,9),true,(106503/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[26, 7, 40],⟨areaIndex (1,3,8),false,(335459/500000)⟩⟩, .regular ⟨.polynomial 16,[13, 55, 1],⟨areaIndex (1,4,9),true,(60567/200000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 49, 42],⟨areaIndex (2,3,4),true,(298511/1000000)⟩⟩, .regular ⟨.polynomial 18,[43, 7, 38],⟨areaIndex (3,4,9),true,(57071/200000)⟩⟩,
   .regular ⟨.polynomial 19,[82],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩, .regular ⟨.polynomial 19,[89],⟨areaIndex (0,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 20,[69],⟨areaIndex (0,1,4),false,(153/500)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (4,5,9),false,(297391/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(297391/500000)⟩, ⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (0,3,4),false,(721/1000)⟩,
   ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (3,4,9),true,(57071/200000)⟩, ⟨areaIndex (2,3,4),true,(298511/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(60567/200000)⟩, ⟨areaIndex (1,3,8),false,(335459/500000)⟩, ⟨areaIndex (4,7,9),true,(106503/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(22477/200000)⟩, ⟨areaIndex (0,4,7),true,(101791/1000000)⟩, ⟨areaIndex (2,4,9),true,(22087/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[50],⟨areaIndex (3,5,9),false,(601137/1000000)⟩⟩, .support 23 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [50, 28] ⟨areaIndex (3,5,7),true,(121849/1000000)⟩,
   .regular ⟨.polynomial 24,[52],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 25,[8],⟨areaIndex (2,4,5),false,(701489/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[61],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[46, 14, 90, 93, 87, 62, 55],⟨areaIndex (4,5,7),true,(132277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[46, 62, 16, 94, 89, 64, 10],⟨areaIndex (3,7,9),true,(134687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[47, 63, 17, 95, 83, 58, 50],⟨areaIndex (7,8,9),true,(113493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, true⟩,[10, 56, 89, 92, 46, 45],⟨areaIndex (0,8,9),false,(150923/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[11, 57, 90, 93, 96, 67, 20],⟨areaIndex (2,8,9),true,(5953/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[46, 52, 87, 90, 94, 56, 22],⟨areaIndex (3,7,8),true,(93671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[2, 3, 88, 89, 104, 84, 83],⟨areaIndex (1,2,7),true,(57961/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(57961/500000)⟩, ⟨areaIndex (3,7,8),true,(93671/1000000)⟩, ⟨areaIndex (2,8,9),true,(5953/62500)⟩,
   ⟨areaIndex (0,8,9),false,(150923/200000)⟩, ⟨areaIndex (7,8,9),true,(113493/1000000)⟩, ⟨areaIndex (3,7,9),true,(134687/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(132277/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(701489/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (3,5,7),true,(121849/1000000)⟩, ⟨areaIndex (3,5,9),false,(601137/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[47, 68, 32, 0, 73, 2, 55],⟨areaIndex (7,8,9),true,(57797/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[47, 61, 28, 81, 32, 17],⟨areaIndex (3,8,9),true,(4009/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[47, 12, 78, 83, 86, 72, 67],⟨areaIndex (2,7,9),true,(110469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[22, 4, 78, 84, 106, 101, 96],⟨areaIndex (0,4,7),true,(24111/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[23, 5, 79, 85, 87, 31],⟨areaIndex (1,4,7),true,(114273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[48, 25, 79, 0, 107, 99, 96],⟨areaIndex (0,5,7),true,(58383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[48, 60, 80, 82, 89, 68, 22],⟨areaIndex (3,4,7),true,(160011/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[49, 61, 81, 83, 87, 65, 5],⟨areaIndex (3,7,8),true,(111811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[50, 62, 82, 84, 35, 64, 63],⟨areaIndex (4,7,8),true,(96639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[16, 69, 76, 38, 108, 59, 58],⟨areaIndex (0,8,9),false,(742619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[17, 70, 77, 39, 94, 54, 53],⟨areaIndex (1,8,9),false,(742401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[20, 21, 77, 32, 116, 115, 113],⟨areaIndex (0,1,7),true,(116991/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(116991/1000000)⟩, ⟨areaIndex (1,8,9),false,(742401/1000000)⟩, ⟨areaIndex (0,8,9),false,(742619/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(96639/1000000)⟩, ⟨areaIndex (3,7,8),true,(111811/1000000)⟩, ⟨areaIndex (3,4,7),true,(160011/500000)⟩,
   ⟨areaIndex (0,5,7),true,(58383/500000)⟩, ⟨areaIndex (1,4,7),true,(114273/1000000)⟩, ⟨areaIndex (0,4,7),true,(24111/200000)⟩,
   ⟨areaIndex (2,7,9),true,(110469/1000000)⟩, ⟨areaIndex (3,8,9),true,(4009/40000)⟩, ⟨areaIndex (7,8,9),true,(57797/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[51, 68, 70, 72, 109, 8, 6],⟨areaIndex (0,7,8),true,(101283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[52, 69, 71, 73, 83, 36, 78],⟨areaIndex (2,8,9),true,(125833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[52, 69, 12, 74, 40, 108, 105],⟨areaIndex (0,5,8),true,(489/4000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[53, 70, 13, 75, 61, 46],⟨areaIndex (1,3,8),false,(320093/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,4, true⟩,[54, 71, 14, 76, 99, 34],⟨areaIndex (1,4,8),true,(133581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[55, 72, 15, 77, 38, 85, 14],⟨areaIndex (2,7,8),true,(48969/500000)⟩⟩,
   .support 26 ⟨areaIndex (1,3,4), areaIndex (0,1,3), areaIndex (0,3,4), (20164/15625)⟩ [101, 33] ⟨areaIndex (0,3,4),true,(153131/500000)⟩, .support 27 ⟨areaIndex (1,3,4), areaIndex (3,4,9), areaIndex (1,4,9), (20164/15625)⟩ [102, 57] ⟨areaIndex (1,4,9),true,(160391/500000)⟩,
   .support 28 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [85, 28] ⟨areaIndex (2,4,9),true,(2706/15625)⟩, .regular ⟨.polynomial 29,[96, 12],⟨areaIndex (1,3,4),true,(696489/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 119, 103],⟨areaIndex (0,1,3),true,(302991/1000000)⟩⟩, .regular ⟨.polynomial 31,[123, 19, 91],⟨areaIndex (0,2,4),true,(61311/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(61311/200000)⟩, ⟨areaIndex (0,1,3),true,(302991/1000000)⟩, ⟨areaIndex (1,3,4),true,(696489/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(2706/15625)⟩, ⟨areaIndex (1,4,9),true,(160391/500000)⟩, ⟨areaIndex (0,3,4),true,(153131/500000)⟩,
   ⟨areaIndex (2,7,8),true,(48969/500000)⟩, ⟨areaIndex (1,4,8),true,(133581/1000000)⟩, ⟨areaIndex (1,3,8),false,(320093/500000)⟩,
   ⟨areaIndex (0,5,8),true,(489/4000)⟩, ⟨areaIndex (2,8,9),true,(125833/1000000)⟩, ⟨areaIndex (0,7,8),true,(101283/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 32,[121, 113, 29],⟨areaIndex (0,3,9),true,(320687/1000000)⟩⟩, .regular ⟨.polynomial 33,[21, 114, 45],⟨areaIndex (0,4,9),true,(160029/500000)⟩⟩,
   .regular ⟨.polynomial 34,[20, 115, 80],⟨areaIndex (0,5,9),true,(151383/500000)⟩⟩, .regular ⟨.polynomial 35,[14, 116, 26],⟨areaIndex (0,8,9),true,(309877/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[28, 23, 96],⟨areaIndex (1,2,4),true,(64639/200000)⟩⟩, .regular ⟨.polynomial 37,[29, 104, 11],⟨areaIndex (1,2,8),true,(15343/50000)⟩⟩,
   .regular ⟨.polynomial 38,[111, 105, 22],⟨areaIndex (1,3,8),true,(297811/1000000)⟩⟩, .regular ⟨.polynomial 39,[106, 105, 30],⟨areaIndex (1,8,9),true,(150797/500000)⟩⟩,
   .regular ⟨.polynomial 40,[100, 98, 38],⟨areaIndex (2,4,5),true,(318277/1000000)⟩⟩, .regular ⟨.polynomial 41,[99, 30, 87],⟨areaIndex (2,5,9),true,(296469/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[94, 32, 89],⟨areaIndex (3,4,9),true,(11449/40000)⟩⟩, .regular ⟨.polynomial 43,[140, 129, 137, 11, 48],⟨areaIndex (0,2,5),true,(121433/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(121433/1000000)⟩, ⟨areaIndex (3,4,9),true,(11449/40000)⟩, ⟨areaIndex (2,5,9),true,(296469/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(318277/1000000)⟩, ⟨areaIndex (1,8,9),true,(150797/500000)⟩, ⟨areaIndex (1,3,8),true,(297811/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(15343/50000)⟩, ⟨areaIndex (1,2,4),true,(64639/200000)⟩, ⟨areaIndex (0,8,9),true,(309877/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(151383/500000)⟩, ⟨areaIndex (0,4,9),true,(160029/500000)⟩, ⟨areaIndex (0,3,9),true,(320687/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[13, 130, 138, 17, 49],⟨areaIndex (0,3,5),true,(37033/200000)⟩⟩, .regular ⟨.polynomial 1,[8, 68, 121, 15, 80],⟨areaIndex (1,2,3),true,(55679/500000)⟩⟩,
   .regular ⟨.polynomial 2,[16, 113, 119, 21, 22],⟨areaIndex (1,4,7),true,(15073/125000)⟩⟩, .regular ⟨.polynomial 3,[1, 4, 17, 109, 46],⟨areaIndex (1,3,9),true,(26809/200000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 5, 0, 100, 86],⟨areaIndex (3,8,9),true,(54627/500000)⟩⟩, .regular ⟨.polynomial 46,[112, 6, 111, 103, 48],⟨areaIndex (3,5,9),true,(20197/100000)⟩⟩,
   .regular ⟨.polynomial 6,[145, 104, 136, 20, 56],⟨areaIndex (1,4,5),true,(65369/500000)⟩⟩, .regular ⟨.polynomial 7,[21, 98, 23, 103, 81],⟨areaIndex (1,4,8),true,(426/3125)⟩⟩,
   .regular ⟨.polynomial 9,[11, 2, 10, 106, 53],⟨areaIndex (4,5,9),true,(203879/1000000)⟩⟩, .regular ⟨.polynomial 47,[26, 111, 38, 9, 142, 12, 54],⟨areaIndex (0,4,7),true,(16807/125000)⟩⟩,
   .regular ⟨.polynomial 13,[24, 43, 11, 46, 6, 114, 89],⟨areaIndex (2,3,7),true,(68537/500000)⟩⟩, .regular ⟨.polynomial 48,[4, 144, 141, 128, 149, 40, 60],⟨areaIndex (3,5,7),true,(8263/50000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(8263/50000)⟩, ⟨areaIndex (2,3,7),true,(68537/500000)⟩, ⟨areaIndex (0,4,7),true,(16807/125000)⟩,
   ⟨areaIndex (4,5,9),true,(203879/1000000)⟩, ⟨areaIndex (1,4,8),true,(426/3125)⟩, ⟨areaIndex (1,4,5),true,(65369/500000)⟩,
   ⟨areaIndex (3,5,9),true,(20197/100000)⟩, ⟨areaIndex (3,8,9),true,(54627/500000)⟩, ⟨areaIndex (1,3,9),true,(26809/200000)⟩,
   ⟨areaIndex (1,4,7),true,(15073/125000)⟩, ⟨areaIndex (1,2,3),true,(55679/500000)⟩, ⟨areaIndex (0,3,5),true,(37033/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 49,[142, 7, 21, 108, 22, 106, 60],⟨areaIndex (0,3,8),true,(114467/1000000)⟩⟩, .regular ⟨.polynomial 50,[16, 8, 15, 109, 28, 107, 61],⟨areaIndex (2,3,8),true,(65949/500000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 118, 16, 43, 120, 56, 59],⟨areaIndex (4,7,9),true,(174703/1000000)⟩⟩, .regular ⟨.polynomial 51,[14, 106, 24, 111, 26, 107, 62],⟨areaIndex (0,4,8),true,(62549/500000)⟩⟩,
   .regular ⟨.polynomial 52,[123, 107, 18, 112, 122, 108, 63],⟨areaIndex (2,4,8),true,(62469/500000)⟩⟩, .regular ⟨.polynomial 53,[4, 1, 113],⟨areaIndex (0,3,4),true,(66513/200000)⟩⟩,
   .regular ⟨.polynomial 54,[8, 143, 3],⟨areaIndex (0,4,9),true,(402159/1000000)⟩⟩, .regular ⟨.polynomial 55,[55, 16, 123],⟨areaIndex (1,2,4),true,(164753/500000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 3, 116],⟨areaIndex (2,3,4),true,(87459/250000)⟩⟩, .regular ⟨.polynomial 18,[117, 16, 112],⟨areaIndex (3,4,9),true,(147627/500000)⟩⟩,
   .regular ⟨.polynomial 19,[4],⟨areaIndex (0,1,3),false,(133487/200000)⟩⟩, .regular ⟨.polynomial 19,[36],⟨areaIndex (0,3,4),false,(697009/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(697009/1000000)⟩, ⟨areaIndex (0,1,3),false,(133487/200000)⟩, ⟨areaIndex (3,4,9),true,(147627/500000)⟩,
   ⟨areaIndex (2,3,4),true,(87459/250000)⟩, ⟨areaIndex (1,2,4),true,(164753/500000)⟩, ⟨areaIndex (0,4,9),true,(402159/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(66513/200000)⟩, ⟨areaIndex (2,4,8),true,(62469/500000)⟩, ⟨areaIndex (0,4,8),true,(62549/500000)⟩,
   ⟨areaIndex (4,7,9),true,(174703/1000000)⟩, ⟨areaIndex (2,3,8),true,(65949/500000)⟩, ⟨areaIndex (0,3,8),true,(114467/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 20,[38],⟨areaIndex (0,1,4),false,(303511/1000000)⟩⟩, .regular ⟨.polynomial 21,[16],⟨areaIndex (3,4,9),false,(338129/500000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(584883/1000000)⟩⟩, .support 56 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [33, 47] ⟨areaIndex (1,2,3),true,(114829/1000000)⟩,
   .regular ⟨.polynomial 25,[7],⟨areaIndex (2,4,5),false,(162541/250000)⟩⟩, .regular ⟨.polynomial 25,[32],⟨areaIndex (2,3,4),false,(681723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[119, 19, 163, 166, 160, 33, 128],⟨areaIndex (4,5,7),true,(17053/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[119, 135, 21, 167, 42, 137, 9],⟨areaIndex (3,7,9),true,(14037/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[120, 136, 22, 168, 40, 54, 123],⟨areaIndex (7,8,9),true,(977/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[59, 0, 158, 56, 174, 39, 153],⟨areaIndex (1,2,7),true,(59891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[117, 138, 31, 0, 38, 56, 125],⟨areaIndex (7,8,9),true,(24621/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[117, 131, 27, 40, 31, 13],⟨areaIndex (3,8,9),true,(112261/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(112261/1000000)⟩, ⟨areaIndex (7,8,9),true,(24621/200000)⟩, ⟨areaIndex (1,2,7),true,(59891/500000)⟩,
   ⟨areaIndex (7,8,9),true,(977/8000)⟩, ⟨areaIndex (3,7,9),true,(14037/100000)⟩, ⟨areaIndex (4,5,7),true,(17053/125000)⟩,
   ⟨areaIndex (2,3,4),false,(681723/1000000)⟩, ⟨areaIndex (2,4,5),false,(162541/250000)⟩, ⟨areaIndex (1,2,3),true,(114829/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(584883/1000000)⟩, ⟨areaIndex (3,4,9),false,(338129/500000)⟩, ⟨areaIndex (0,1,4),false,(303511/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[117, 24, 148, 153, 156, 142, 38],⟨areaIndex (2,7,9),true,(11211/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[57, 65, 148, 154, 51, 29],⟨areaIndex (1,4,7),true,(60491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[116, 128, 148, 150, 52, 136, 16],⟨areaIndex (3,4,7),true,(80307/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[117, 129, 149, 151, 44, 133, 3],⟨areaIndex (3,7,8),true,(22963/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[118, 130, 150, 152, 32, 132, 131],⟨areaIndex (4,7,8),true,(97217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[66, 6, 151, 152, 180, 25, 22],⟨areaIndex (0,4,7),true,(145263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[67, 7, 152, 153, 180, 63, 51],⟨areaIndex (0,5,7),true,(122941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[13, 139, 26, 29, 178, 129, 128],⟨areaIndex (0,8,9),false,(730339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[14, 140, 27, 30, 16, 126],⟨areaIndex (1,3,8),false,(592743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[15, 141, 28, 31, 25, 59],⟨areaIndex (1,4,8),true,(34519/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[16, 142, 29, 32, 166, 126, 125],⟨areaIndex (1,8,9),false,(724731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[17, 143, 30, 33, 50, 145],⟨areaIndex (4,5,8),true,(1891/20000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(1891/20000)⟩, ⟨areaIndex (1,8,9),false,(724731/1000000)⟩, ⟨areaIndex (1,4,8),true,(34519/200000)⟩,
   ⟨areaIndex (1,3,8),false,(592743/1000000)⟩, ⟨areaIndex (0,8,9),false,(730339/1000000)⟩, ⟨areaIndex (0,5,7),true,(122941/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(145263/1000000)⟩, ⟨areaIndex (4,7,8),true,(97217/1000000)⟩, ⟨areaIndex (3,7,8),true,(22963/200000)⟩,
   ⟨areaIndex (3,4,7),true,(80307/250000)⟩, ⟨areaIndex (1,4,7),true,(60491/500000)⟩, ⟨areaIndex (2,7,9),true,(11211/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[93, 36, 150, 37, 189, 61, 186],⟨areaIndex (0,1,7),true,(60043/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[20, 18, 151, 153, 94, 147],⟨areaIndex (3,5,7),false,(474827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[125, 2, 144, 146, 183, 8, 7],⟨areaIndex (0,7,8),true,(106267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[126, 3, 145, 147, 157, 66, 53],⟨areaIndex (2,8,9),true,(6939/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[26, 143, 16, 148, 51, 182, 61],⟨areaIndex (0,5,8),true,(134521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[27, 144, 17, 149, 160, 56, 55],⟨areaIndex (2,5,8),true,(316817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[28, 145, 18, 150, 43, 158, 17],⟨areaIndex (2,7,8),true,(101689/1000000)⟩⟩, .support 26 ⟨areaIndex (1,3,4), areaIndex (0,1,3), areaIndex (0,3,4), (20164/15625)⟩ [69, 32] ⟨areaIndex (0,3,4),true,(33627/100000)⟩,
   .support 28 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [58, 27] ⟨areaIndex (2,4,9),true,(38451/200000)⟩, .regular ⟨.polynomial 29,[168, 16],⟨areaIndex (1,3,4),true,(697067/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 191, 175],⟨areaIndex (0,1,3),true,(153043/500000)⟩⟩, .regular ⟨.polynomial 31,[195, 17, 163],⟨areaIndex (0,2,4),true,(331263/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(331263/1000000)⟩, ⟨areaIndex (0,1,3),true,(153043/500000)⟩, ⟨areaIndex (1,3,4),true,(697067/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(38451/200000)⟩, ⟨areaIndex (0,3,4),true,(33627/100000)⟩, ⟨areaIndex (2,7,8),true,(101689/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(316817/1000000)⟩, ⟨areaIndex (0,5,8),true,(134521/1000000)⟩, ⟨areaIndex (2,8,9),true,(6939/50000)⟩,
   ⟨areaIndex (0,7,8),true,(106267/1000000)⟩, ⟨areaIndex (3,5,7),false,(474827/1000000)⟩, ⟨areaIndex (0,1,7),true,(60043/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 32,[193, 185, 28],⟨areaIndex (0,3,9),true,(32637/100000)⟩⟩, .regular ⟨.polynomial 33,[19, 186, 46],⟨areaIndex (0,4,9),true,(206483/500000)⟩⟩,
   .regular ⟨.polynomial 34,[19, 187, 152],⟨areaIndex (0,5,9),true,(308941/1000000)⟩⟩, .regular ⟨.polynomial 35,[12, 188, 28],⟨areaIndex (0,8,9),true,(80593/250000)⟩⟩,
   .regular ⟨.polynomial 36,[30, 26, 168],⟨areaIndex (1,2,4),true,(83441/250000)⟩⟩, .regular ⟨.polynomial 37,[31, 176, 10],⟨areaIndex (1,2,8),true,(314471/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[183, 177, 26],⟨areaIndex (1,3,8),true,(60163/200000)⟩⟩, .regular ⟨.polynomial 40,[171, 169, 36],⟨areaIndex (2,4,5),true,(40303/125000)⟩⟩,
   .regular ⟨.polynomial 41,[170, 31, 158],⟨areaIndex (2,5,9),true,(29811/100000)⟩⟩, .regular ⟨.polynomial 57,[165, 163, 21],⟨areaIndex (3,4,5),true,(5611/20000)⟩⟩,
   .regular ⟨.polynomial 42,[166, 34, 161],⟨areaIndex (3,4,9),true,(298261/1000000)⟩⟩, .regular ⟨.polynomial 43,[212, 201, 209, 11, 46],⟨areaIndex (0,2,5),true,(13/100)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(13/100)⟩, ⟨areaIndex (3,4,9),true,(298261/1000000)⟩, ⟨areaIndex (3,4,5),true,(5611/20000)⟩,
   ⟨areaIndex (2,5,9),true,(29811/100000)⟩, ⟨areaIndex (2,4,5),true,(40303/125000)⟩, ⟨areaIndex (1,3,8),true,(60163/200000)⟩,
   ⟨areaIndex (1,2,8),true,(314471/1000000)⟩, ⟨areaIndex (1,2,4),true,(83441/250000)⟩, ⟨areaIndex (0,8,9),true,(80593/250000)⟩,
   ⟨areaIndex (0,5,9),true,(308941/1000000)⟩, ⟨areaIndex (0,4,9),true,(206483/500000)⟩, ⟨areaIndex (0,3,9),true,(32637/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 44,[13, 202, 210, 16, 47],⟨areaIndex (0,3,5),true,(98413/500000)⟩⟩, .regular ⟨.polynomial 58,[14, 66, 211, 15, 154],⟨areaIndex (0,1,4),true,(21177/200000)⟩⟩,
   .regular ⟨.polynomial 1,[9, 70, 194, 16, 153],⟨areaIndex (1,2,3),true,(24503/200000)⟩⟩, .regular ⟨.polynomial 2,[17, 186, 192, 29, 30],⟨areaIndex (1,4,7),true,(136447/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 5, 18, 182, 46],⟨areaIndex (1,3,9),true,(74347/500000)⟩⟩, .regular ⟨.polynomial 45,[10, 6, 0, 173, 159],⟨areaIndex (3,8,9),true,(28947/250000)⟩⟩,
   .regular ⟨.polynomial 46,[185, 7, 184, 8, 48],⟨areaIndex (3,5,9),true,(553/2500)⟩⟩, .regular ⟨.polynomial 6,[5, 9, 209, 21, 55],⟨areaIndex (1,4,5),true,(135627/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[15, 176, 22, 63, 50],⟨areaIndex (1,4,8),true,(173281/1000000)⟩⟩, .regular ⟨.polynomial 60,[13, 177, 64, 11, 51],⟨areaIndex (4,5,8),true,(477/5000)⟩⟩,
   .regular ⟨.polynomial 61,[14, 11, 25, 12, 52],⟨areaIndex (4,5,9),true,(110091/500000)⟩⟩, .regular ⟨.polynomial 62,[13, 34, 213, 200, 10, 7, 59],⟨areaIndex (1,5,7),true,(49637/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(49637/500000)⟩, ⟨areaIndex (4,5,9),true,(110091/500000)⟩, ⟨areaIndex (4,5,8),true,(477/5000)⟩,
   ⟨areaIndex (1,4,8),true,(173281/1000000)⟩, ⟨areaIndex (1,4,5),true,(135627/1000000)⟩, ⟨areaIndex (3,5,9),true,(553/2500)⟩,
   ⟨areaIndex (3,8,9),true,(28947/250000)⟩, ⟨areaIndex (1,3,9),true,(74347/500000)⟩, ⟨areaIndex (1,4,7),true,(136447/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(24503/200000)⟩, ⟨areaIndex (0,1,4),true,(21177/200000)⟩, ⟨areaIndex (0,3,5),true,(98413/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 63,[13, 50, 27, 201, 190, 8, 54],⟨areaIndex (1,7,9),true,(97247/1000000)⟩⟩, .regular ⟨.polynomial 13,[27, 48, 14, 51, 8, 189, 164],⟨areaIndex (2,3,7),true,(28559/200000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 219, 216, 203, 224, 47, 36],⟨areaIndex (0,1,4),true,(21539/200000)⟩⟩, .regular ⟨.polynomial 48,[7, 220, 217, 204, 225, 48, 62],⟨areaIndex (3,5,7),true,(168483/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[218, 10, 25, 184, 26, 182, 61],⟨areaIndex (0,3,8),true,(66599/500000)⟩⟩, .regular ⟨.polynomial 50,[21, 11, 20, 185, 32, 183, 62],⟨areaIndex (2,3,8),true,(709/5000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 194, 21, 51, 196, 59, 135],⟨areaIndex (4,7,9),true,(89473/500000)⟩⟩, .regular ⟨.polynomial 51,[18, 182, 28, 187, 30, 9, 138],⟨areaIndex (0,4,8),true,(3251/25000)⟩⟩,
   .regular ⟨.polynomial 52,[199, 183, 23, 188, 198, 10, 139],⟨areaIndex (2,4,8),true,(125563/1000000)⟩⟩, .regular ⟨.polynomial 53,[4, 1, 189],⟨areaIndex (0,3,4),true,(178119/500000)⟩⟩,
   .regular ⟨.polynomial 54,[52, 219, 3],⟨areaIndex (0,4,9),true,(417209/1000000)⟩⟩, .regular ⟨.polynomial 55,[61, 19, 199],⟨areaIndex (1,2,4),true,(349229/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(349229/1000000)⟩, ⟨areaIndex (0,4,9),true,(417209/1000000)⟩, ⟨areaIndex (0,3,4),true,(178119/500000)⟩,
   ⟨areaIndex (2,4,8),true,(125563/1000000)⟩, ⟨areaIndex (0,4,8),true,(3251/25000)⟩, ⟨areaIndex (4,7,9),true,(89473/500000)⟩,
   ⟨areaIndex (2,3,8),true,(709/5000)⟩, ⟨areaIndex (0,3,8),true,(66599/500000)⟩, ⟨areaIndex (3,5,7),true,(168483/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(21539/200000)⟩, ⟨areaIndex (2,3,7),true,(28559/200000)⟩, ⟨areaIndex (1,7,9),true,(97247/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 64,[207, 11, 61],⟨areaIndex (1,8,9),true,(39169/125000)⟩⟩, .regular ⟨.polynomial 17,[7, 4, 193],⟨areaIndex (2,3,4),true,(360363/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[194, 192, 16],⟨areaIndex (3,4,5),true,(1407/5000)⟩⟩, .regular ⟨.polynomial 18,[195, 21, 190],⟨areaIndex (3,4,9),true,(75447/250000)⟩⟩,
   .regular ⟨.polynomial 19,[41],⟨areaIndex (0,3,4),false,(346957/500000)⟩⟩, .regular ⟨.polynomial 20,[43],⟨areaIndex (0,1,4),false,(302933/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[15],⟨areaIndex (1,3,4),false,(178461/200000)⟩⟩, .regular ⟨.polynomial 21,[20],⟨areaIndex (3,4,9),false,(131991/200000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(578349/1000000)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (3,5,9),false,(598737/1000000)⟩⟩,
   .support 56 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [40, 61] ⟨areaIndex (1,2,3),true,(132261/1000000)⟩, .regular ⟨.polynomial 24,[8],⟨areaIndex (2,3,5),false,(3593/5000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(3593/5000)⟩, ⟨areaIndex (1,2,3),true,(132261/1000000)⟩, ⟨areaIndex (3,5,9),false,(598737/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(578349/1000000)⟩, ⟨areaIndex (3,4,9),false,(131991/200000)⟩, ⟨areaIndex (1,3,4),false,(178461/200000)⟩,
   ⟨areaIndex (0,1,4),false,(302933/1000000)⟩, ⟨areaIndex (0,3,4),false,(346957/500000)⟩, ⟨areaIndex (3,4,9),true,(75447/250000)⟩,
   ⟨areaIndex (3,4,5),true,(1407/5000)⟩, ⟨areaIndex (2,3,4),true,(360363/1000000)⟩, ⟨areaIndex (1,8,9),true,(39169/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 25,[10],⟨areaIndex (2,4,5),false,(639637/1000000)⟩⟩, .regular ⟨.polynomial 25,[41],⟨areaIndex (2,3,4),false,(84697/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[199, 24, 243, 246, 240, 42, 11],⟨areaIndex (4,5,7),true,(34279/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[200, 25, 244, 247, 58, 57, 205],⟨areaIndex (5,7,8),true,(123363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[200, 216, 70, 248, 48, 60, 203],⟨areaIndex (7,8,9),true,(2523/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,5, false⟩,[12, 209, 21, 24, 41, 5, 4],⟨areaIndex (2,5,8),false,(36857/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[70, 1, 239, 63, 255, 48, 234],⟨areaIndex (1,2,7),true,(121201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[198, 219, 39, 0, 18, 63, 206],⟨areaIndex (7,8,9),true,(127463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[13, 212, 35, 49, 39, 16],⟨areaIndex (3,8,9),true,(29309/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[198, 29, 33, 234, 237, 223, 48],⟨areaIndex (2,7,9),true,(14033/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[73, 78, 229, 235, 60, 37],⟨areaIndex (1,4,7),true,(27311/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[197, 209, 34, 35, 61, 20, 19],⟨areaIndex (3,4,7),true,(323987/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(323987/1000000)⟩, ⟨areaIndex (1,4,7),true,(27311/200000)⟩, ⟨areaIndex (2,7,9),true,(14033/125000)⟩,
   ⟨areaIndex (3,8,9),true,(29309/250000)⟩, ⟨areaIndex (7,8,9),true,(127463/1000000)⟩, ⟨areaIndex (1,2,7),true,(121201/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(36857/62500)⟩, ⟨areaIndex (7,8,9),true,(2523/20000)⟩, ⟨areaIndex (5,7,8),true,(123363/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(34279/250000)⟩, ⟨areaIndex (2,3,4),false,(84697/125000)⟩, ⟨areaIndex (2,4,5),false,(639637/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[198, 210, 35, 36, 53, 214, 3],⟨areaIndex (3,7,8),true,(115751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[199, 211, 36, 37, 40, 39, 212],⟨areaIndex (4,7,8),true,(5053/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[75, 6, 37, 233, 35, 30, 27],⟨areaIndex (0,4,7),true,(150411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[76, 7, 38, 234, 261, 70, 60],⟨areaIndex (0,5,7),true,(126281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[14, 220, 31, 34, 259, 210, 209],⟨areaIndex (0,8,9),false,(729337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[15, 221, 32, 35, 18, 22],⟨areaIndex (1,3,8),false,(23453/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[16, 222, 33, 36, 30, 68],⟨areaIndex (1,4,8),true,(177107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[17, 223, 34, 37, 247, 207, 206],⟨areaIndex (1,8,9),false,(723517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[18, 224, 35, 38, 60, 29],⟨areaIndex (4,5,8),true,(241/2500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[21, 41, 231, 43, 270, 70, 267],⟨areaIndex (0,1,7),true,(120577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[21, 19, 232, 234, 236, 30, 51],⟨areaIndex (3,7,9),true,(35499/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[17, 19, 76, 233, 23, 225],⟨areaIndex (3,5,7),false,(233347/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(233347/500000)⟩, ⟨areaIndex (3,7,9),true,(35499/250000)⟩, ⟨areaIndex (0,1,7),true,(120577/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(241/2500)⟩, ⟨areaIndex (1,8,9),false,(723517/1000000)⟩, ⟨areaIndex (1,4,8),true,(177107/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(23453/40000)⟩, ⟨areaIndex (0,8,9),false,(729337/1000000)⟩, ⟨areaIndex (0,5,7),true,(126281/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(150411/1000000)⟩, ⟨areaIndex (4,7,8),true,(5053/50000)⟩, ⟨areaIndex (3,7,8),true,(115751/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[207, 3, 226, 228, 265, 9, 8],⟨areaIndex (0,7,8),true,(107637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[208, 4, 227, 229, 72, 38, 70],⟨areaIndex (0,8,9),true,(329331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[209, 5, 228, 230, 240, 77, 65],⟨areaIndex (2,8,9),true,(142123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[31, 226, 18, 231, 62, 265, 72],⟨areaIndex (0,5,8),true,(138061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[32, 227, 19, 232, 243, 68, 67],⟨areaIndex (2,5,8),true,(319339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[33, 228, 20, 233, 51, 241, 19],⟨areaIndex (2,7,8),true,(102731/1000000)⟩⟩,
   .support 28 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [69, 29] ⟨areaIndex (2,4,9),true,(24377/125000)⟩, .regular ⟨.polynomial 29,[250, 17],⟨areaIndex (1,3,4),true,(70091/100000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 273, 257],⟨areaIndex (0,1,3),true,(306577/1000000)⟩⟩, .regular ⟨.polynomial 31,[277, 18, 245],⟨areaIndex (0,2,4),true,(336411/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[275, 267, 11],⟨areaIndex (0,3,9),true,(81999/250000)⟩⟩, .regular ⟨.polynomial 33,[20, 268, 52],⟨areaIndex (0,4,9),true,(422357/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(422357/1000000)⟩, ⟨areaIndex (0,3,9),true,(81999/250000)⟩, ⟨areaIndex (0,2,4),true,(336411/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(306577/1000000)⟩, ⟨areaIndex (1,3,4),true,(70091/100000)⟩, ⟨areaIndex (2,4,9),true,(24377/125000)⟩,
   ⟨areaIndex (2,7,8),true,(102731/1000000)⟩, ⟨areaIndex (2,5,8),true,(319339/1000000)⟩, ⟨areaIndex (0,5,8),true,(138061/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(142123/1000000)⟩, ⟨areaIndex (0,8,9),true,(329331/1000000)⟩, ⟨areaIndex (0,7,8),true,(107637/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 34,[20, 269, 234],⟨areaIndex (0,5,9),true,(312281/1000000)⟩⟩, .regular ⟨.polynomial 36,[30, 26, 249],⟨areaIndex (1,2,4),true,(87689/250000)⟩⟩,
   .regular ⟨.polynomial 37,[31, 257, 8],⟨areaIndex (1,2,8),true,(79233/250000)⟩⟩, .regular ⟨.polynomial 38,[264, 258, 26],⟨areaIndex (1,3,8),true,(301751/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[252, 250, 37],⟨areaIndex (2,4,5),true,(80779/250000)⟩⟩, .regular ⟨.polynomial 41,[251, 31, 239],⟨areaIndex (2,5,9),true,(37283/125000)⟩⟩,
   .regular ⟨.polynomial 57,[246, 244, 21],⟨areaIndex (3,4,5),true,(353/1250)⟩⟩, .regular ⟨.polynomial 42,[247, 34, 242],⟨areaIndex (3,4,9),true,(75809/250000)⟩⟩,
   .regular ⟨.polynomial 43,[293, 282, 290, 10, 50],⟨areaIndex (0,2,5),true,(32957/250000)⟩⟩, .regular ⟨.polynomial 44,[12, 283, 291, 59, 51],⟨areaIndex (0,3,5),true,(203483/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[13, 74, 292, 14, 235],⟨areaIndex (0,1,4),true,(6739/62500)⟩⟩, .regular ⟨.polynomial 2,[15, 266, 272, 28, 29],⟨areaIndex (1,4,7),true,(69633/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(69633/500000)⟩, ⟨areaIndex (0,1,4),true,(6739/62500)⟩, ⟨areaIndex (0,3,5),true,(203483/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(32957/250000)⟩, ⟨areaIndex (3,4,9),true,(75809/250000)⟩, ⟨areaIndex (3,4,5),true,(353/1250)⟩,
   ⟨areaIndex (2,5,9),true,(37283/125000)⟩, ⟨areaIndex (2,4,5),true,(80779/250000)⟩, ⟨areaIndex (1,3,8),true,(301751/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(79233/250000)⟩, ⟨areaIndex (1,2,4),true,(87689/250000)⟩, ⟨areaIndex (0,5,9),true,(312281/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 3,[49, 4, 16, 262, 46],⟨areaIndex (1,3,9),true,(155393/1000000)⟩⟩, .regular ⟨.polynomial 45,[9, 5, 0, 253, 54],⟨areaIndex (3,8,9),true,(118741/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[265, 6, 264, 7, 48],⟨areaIndex (3,5,9),true,(112939/500000)⟩⟩, .regular ⟨.polynomial 6,[4, 8, 289, 19, 58],⟨areaIndex (1,4,5),true,(68909/500000)⟩⟩,
   .regular ⟨.polynomial 59,[14, 256, 20, 67, 50],⟨areaIndex (1,4,8),true,(178029/1000000)⟩⟩, .regular ⟨.polynomial 60,[12, 257, 68, 10, 51],⟨areaIndex (4,5,8),true,(96681/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[13, 10, 23, 11, 52],⟨areaIndex (4,5,9),true,(225883/1000000)⟩⟩, .regular ⟨.polynomial 62,[12, 33, 293, 280, 9, 7, 62],⟨areaIndex (1,5,7),true,(102373/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[12, 49, 25, 281, 270, 8, 54],⟨areaIndex (1,7,9),true,(50061/500000)⟩⟩, .regular ⟨.polynomial 13,[25, 47, 13, 50, 8, 269, 244],⟨areaIndex (2,3,7),true,(72621/500000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 299, 296, 283, 304, 46, 34],⟨areaIndex (0,1,4),true,(55279/500000)⟩⟩, .regular ⟨.polynomial 48,[7, 300, 297, 284, 305, 47, 65],⟨areaIndex (3,5,7),true,(42581/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(42581/250000)⟩, ⟨areaIndex (0,1,4),true,(55279/500000)⟩, ⟨areaIndex (2,3,7),true,(72621/500000)⟩,
   ⟨areaIndex (1,7,9),true,(50061/500000)⟩, ⟨areaIndex (1,5,7),true,(102373/1000000)⟩, ⟨areaIndex (4,5,9),true,(225883/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(96681/1000000)⟩, ⟨areaIndex (1,4,8),true,(178029/1000000)⟩, ⟨areaIndex (1,4,5),true,(68909/500000)⟩,
   ⟨areaIndex (3,5,9),true,(112939/500000)⟩, ⟨areaIndex (3,8,9),true,(118741/1000000)⟩, ⟨areaIndex (1,3,9),true,(155393/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 49,[298, 10, 23, 264, 24, 262, 63],⟨areaIndex (0,3,8),true,(5489/40000)⟩⟩, .regular ⟨.polynomial 50,[20, 11, 19, 265, 30, 263, 64],⟨areaIndex (2,3,8),true,(145659/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 274, 20, 50, 276, 59, 62],⟨areaIndex (4,7,9),true,(45363/250000)⟩⟩, .regular ⟨.polynomial 51,[17, 262, 26, 267, 28, 9, 65],⟨areaIndex (0,4,8),true,(5323/40000)⟩⟩,
   .regular ⟨.polynomial 52,[279, 263, 22, 268, 278, 10, 66],⟨areaIndex (2,4,8),true,(126289/1000000)⟩⟩, .regular ⟨.polynomial 53,[4, 1, 269],⟨areaIndex (0,3,4),true,(3633/10000)⟩⟩,
   .regular ⟨.polynomial 55,[59, 18, 278],⟨areaIndex (1,2,4),true,(353467/1000000)⟩⟩, .regular ⟨.polynomial 64,[286, 10, 59],⟨areaIndex (1,8,9),true,(64117/200000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 3, 272],⟨areaIndex (2,3,4),true,(91237/250000)⟩⟩, .regular ⟨.polynomial 65,[273, 271, 15],⟨areaIndex (3,4,5),true,(282681/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[274, 20, 269],⟨areaIndex (3,4,9),true,(304741/1000000)⟩⟩, .regular ⟨.polynomial 19,[38],⟨areaIndex (0,3,4),false,(693423/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(693423/1000000)⟩, ⟨areaIndex (3,4,9),true,(304741/1000000)⟩, ⟨areaIndex (3,4,5),true,(282681/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(91237/250000)⟩, ⟨areaIndex (1,8,9),true,(64117/200000)⟩, ⟨areaIndex (1,2,4),true,(353467/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(3633/10000)⟩, ⟨areaIndex (2,4,8),true,(126289/1000000)⟩, ⟨areaIndex (0,4,8),true,(5323/40000)⟩,
   ⟨areaIndex (4,7,9),true,(45363/250000)⟩, ⟨areaIndex (2,3,8),true,(145659/1000000)⟩, ⟨areaIndex (0,3,8),true,(5489/40000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 20,[40],⟨areaIndex (0,1,4),false,(29909/100000)⟩⟩, .regular ⟨.polynomial 20,[14],⟨areaIndex (1,3,4),false,(444721/500000)⟩⟩,
   .regular ⟨.polynomial 21,[19],⟨areaIndex (3,4,9),false,(327127/500000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(143849/250000)⟩⟩,
   .regular ⟨.polynomial 22,[6],⟨areaIndex (3,5,9),false,(37341/62500)⟩⟩, .support 56 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [38, 59] ⟨areaIndex (1,2,3),true,(33821/250000)⟩,
   .regular ⟨.polynomial 24,[8],⟨areaIndex (2,3,5),false,(717319/1000000)⟩⟩, .regular ⟨.polynomial 25,[10],⟨areaIndex (2,4,5),false,(158763/250000)⟩⟩,
   .regular ⟨.polynomial 25,[39],⟨areaIndex (2,3,4),false,(169221/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[278, 23, 322, 325, 319, 40, 11],⟨areaIndex (4,5,7),true,(34331/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[279, 24, 323, 326, 54, 53, 284],⟨areaIndex (5,7,8),true,(15541/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[279, 295, 68, 327, 57, 56, 282],⟨areaIndex (7,8,9),true,(7987/62500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(7987/62500)⟩, ⟨areaIndex (5,7,8),true,(15541/125000)⟩, ⟨areaIndex (4,5,7),true,(34331/250000)⟩,
   ⟨areaIndex (2,3,4),false,(169221/250000)⟩, ⟨areaIndex (2,4,5),false,(158763/250000)⟩, ⟨areaIndex (2,3,5),false,(717319/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(33821/250000)⟩, ⟨areaIndex (3,5,9),false,(37341/62500)⟩, ⟨areaIndex (4,5,9),false,(143849/250000)⟩,
   ⟨areaIndex (3,4,9),false,(327127/500000)⟩, ⟨areaIndex (1,3,4),false,(444721/500000)⟩, ⟨areaIndex (0,1,4),false,(29909/100000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,5, false⟩,[12, 288, 20, 23, 39, 5, 4],⟨areaIndex (2,5,8),false,(293577/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[68, 1, 318, 60, 334, 46, 313],⟨areaIndex (1,2,7),true,(60777/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[277, 298, 38, 0, 18, 59, 285],⟨areaIndex (7,8,9),true,(16137/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[13, 291, 34, 47, 38, 16],⟨areaIndex (3,8,9),true,(119633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[277, 28, 32, 313, 316, 302, 46],⟨areaIndex (2,7,9),true,(112279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[71, 76, 308, 314, 30, 23, 25],⟨areaIndex (0,4,7),true,(77109/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[72, 77, 309, 315, 58, 37],⟨areaIndex (1,4,7),true,(34853/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[277, 289, 34, 35, 59, 21, 20],⟨areaIndex (3,4,7),true,(162881/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[278, 290, 35, 36, 52, 294, 4],⟨areaIndex (3,7,8),true,(116177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[279, 291, 36, 37, 40, 39, 292],⟨areaIndex (4,7,8),true,(3177/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[74, 7, 37, 313, 340, 66, 57],⟨areaIndex (0,5,7),true,(127421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[14, 299, 30, 33, 338, 289, 288],⟨areaIndex (0,8,9),false,(729083/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(729083/1000000)⟩, ⟨areaIndex (0,5,7),true,(127421/1000000)⟩, ⟨areaIndex (4,7,8),true,(3177/31250)⟩,
   ⟨areaIndex (3,7,8),true,(116177/1000000)⟩, ⟨areaIndex (3,4,7),true,(162881/500000)⟩, ⟨areaIndex (1,4,7),true,(34853/250000)⟩,
   ⟨areaIndex (0,4,7),true,(77109/500000)⟩, ⟨areaIndex (2,7,9),true,(112279/1000000)⟩, ⟨areaIndex (3,8,9),true,(119633/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(16137/125000)⟩, ⟨areaIndex (1,2,7),true,(60777/500000)⟩, ⟨areaIndex (2,5,8),false,(293577/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[15, 300, 31, 34, 18, 22],⟨areaIndex (1,3,8),false,(36419/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[16, 301, 32, 35, 30, 65],⟨areaIndex (1,4,8),true,(35867/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[17, 302, 33, 36, 326, 286, 285],⟨areaIndex (1,8,9),false,(361569/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[18, 303, 34, 37, 58, 29],⟨areaIndex (4,5,8),true,(19427/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[21, 40, 310, 42, 349, 67, 346],⟨areaIndex (0,1,7),true,(12069/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[21, 19, 311, 313, 315, 30, 50],⟨areaIndex (3,7,9),true,(143467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[17, 19, 72, 312, 23, 304],⟨areaIndex (3,5,7),false,(463467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[286, 3, 305, 307, 344, 13, 8],⟨areaIndex (0,7,8),true,(21687/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[287, 4, 306, 308, 318, 73, 62],⟨areaIndex (2,8,9),true,(71297/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[30, 304, 17, 309, 59, 343, 68],⟨areaIndex (0,5,8),true,(69937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[31, 305, 18, 310, 48, 318, 17],⟨areaIndex (2,7,8),true,(51583/500000)⟩⟩, .support 28 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [65, 27] ⟨areaIndex (2,4,9),true,(12241/62500)⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(12241/62500)⟩, ⟨areaIndex (2,7,8),true,(51583/500000)⟩, ⟨areaIndex (0,5,8),true,(69937/500000)⟩,
   ⟨areaIndex (2,8,9),true,(71297/500000)⟩, ⟨areaIndex (0,7,8),true,(21687/200000)⟩, ⟨areaIndex (3,5,7),false,(463467/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(143467/1000000)⟩, ⟨areaIndex (0,1,7),true,(12069/100000)⟩, ⟨areaIndex (4,5,8),true,(19427/200000)⟩,
   ⟨areaIndex (1,8,9),false,(361569/500000)⟩, ⟨areaIndex (1,4,8),true,(35867/200000)⟩, ⟨areaIndex (1,3,8),false,(36419/62500)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 29,[327, 14],⟨areaIndex (1,3,4),true,(350757/500000)⟩⟩, .regular ⟨.polynomial 30,[8, 350, 334],⟨areaIndex (0,1,3),true,(30669/100000)⟩⟩,
   .regular ⟨.polynomial 31,[354, 20, 322],⟨areaIndex (0,2,4),true,(170109/500000)⟩⟩, .regular ⟨.polynomial 32,[352, 344, 9],⟨areaIndex (0,3,9),true,(329467/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[22, 345, 49],⟨areaIndex (0,4,9),true,(42867/100000)⟩⟩, .regular ⟨.polynomial 34,[18, 346, 311],⟨areaIndex (0,5,9),true,(313421/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[28, 23, 326],⟨areaIndex (1,2,4),true,(176983/500000)⟩⟩, .regular ⟨.polynomial 37,[29, 334, 8],⟨areaIndex (1,2,8),true,(7943/25000)⟩⟩,
   .regular ⟨.polynomial 38,[341, 335, 23],⟨areaIndex (1,3,8),true,(302177/1000000)⟩⟩, .regular ⟨.polynomial 40,[329, 327, 35],⟨areaIndex (2,4,5),true,(80831/250000)⟩⟩,
   .regular ⟨.polynomial 66,[328, 11, 35],⟨areaIndex (2,5,8),true,(160247/500000)⟩⟩, .regular ⟨.polynomial 41,[329, 30, 317],⟨areaIndex (2,5,9),true,(298279/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(298279/1000000)⟩, ⟨areaIndex (2,5,8),true,(160247/500000)⟩, ⟨areaIndex (2,4,5),true,(80831/250000)⟩,
   ⟨areaIndex (1,3,8),true,(302177/1000000)⟩, ⟨areaIndex (1,2,8),true,(7943/25000)⟩, ⟨areaIndex (1,2,4),true,(176983/500000)⟩,
   ⟨areaIndex (0,5,9),true,(313421/1000000)⟩, ⟨areaIndex (0,4,9),true,(42867/100000)⟩, ⟨areaIndex (0,3,9),true,(329467/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(170109/500000)⟩, ⟨areaIndex (0,1,3),true,(30669/100000)⟩, ⟨areaIndex (1,3,4),true,(350757/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 57,[324, 322, 20],⟨areaIndex (3,4,5),true,(56627/200000)⟩⟩, .regular ⟨.polynomial 42,[325, 33, 320],⟨areaIndex (3,4,9),true,(305633/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[371, 360, 368, 11, 49],⟨areaIndex (0,2,5),true,(67353/500000)⟩⟩, .regular ⟨.polynomial 44,[13, 361, 369, 57, 50],⟨areaIndex (0,3,5),true,(26041/125000)⟩⟩,
   .regular ⟨.polynomial 2,[15, 343, 349, 26, 27],⟨areaIndex (1,4,7),true,(17573/125000)⟩⟩, .regular ⟨.polynomial 3,[47, 3, 16, 339, 44],⟨areaIndex (1,3,9),true,(39367/250000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 4, 0, 330, 52],⟨areaIndex (3,8,9),true,(120299/1000000)⟩⟩, .regular ⟨.polynomial 46,[342, 5, 341, 6, 46],⟨areaIndex (3,5,9),true,(22769/100000)⟩⟩,
   .regular ⟨.polynomial 6,[69, 7, 366, 19, 56],⟨areaIndex (1,4,5),true,(139227/1000000)⟩⟩, .regular ⟨.polynomial 59,[14, 333, 20, 64, 48],⟨areaIndex (1,4,8),true,(179517/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[12, 334, 65, 9, 49],⟨areaIndex (4,5,8),true,(3039/31250)⟩⟩, .regular ⟨.polynomial 61,[13, 9, 23, 10, 50],⟨areaIndex (4,5,9),true,(45583/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(45583/200000)⟩, ⟨areaIndex (4,5,8),true,(3039/31250)⟩, ⟨areaIndex (1,4,8),true,(179517/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(139227/1000000)⟩, ⟨areaIndex (3,5,9),true,(22769/100000)⟩, ⟨areaIndex (3,8,9),true,(120299/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(39367/250000)⟩, ⟨areaIndex (1,4,7),true,(17573/125000)⟩, ⟨areaIndex (0,3,5),true,(26041/125000)⟩,
   ⟨areaIndex (0,2,5),true,(67353/500000)⟩, ⟨areaIndex (3,4,9),true,(305633/1000000)⟩, ⟨areaIndex (3,4,5),true,(56627/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 62,[11, 31, 370, 357, 8, 7, 60],⟨areaIndex (1,5,7),true,(25997/250000)⟩⟩, .regular ⟨.polynomial 63,[11, 47, 25, 358, 347, 8, 52],⟨areaIndex (1,7,9),true,(10111/100000)⟩⟩,
   .regular ⟨.polynomial 13,[25, 45, 12, 48, 8, 346, 321],⟨areaIndex (2,3,7),true,(145991/1000000)⟩⟩, .regular ⟨.polynomial 48,[6, 376, 373, 360, 381, 43, 32],⟨areaIndex (0,1,4),true,(55983/500000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 377, 374, 361, 382, 44, 63],⟨areaIndex (3,5,7),true,(86751/500000)⟩⟩, .regular ⟨.polynomial 49,[375, 10, 23, 341, 24, 339, 61],⟨areaIndex (0,3,8),true,(69693/500000)⟩⟩,
   .regular ⟨.polynomial 50,[20, 11, 18, 342, 30, 340, 62],⟨areaIndex (2,3,8),true,(147463/1000000)⟩⟩, .regular ⟨.polynomial 14,[11, 351, 19, 47, 353, 57, 60],⟨areaIndex (4,7,9),true,(182783/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[16, 339, 26, 344, 28, 9, 63],⟨areaIndex (0,4,8),true,(67421/500000)⟩⟩, .regular ⟨.polynomial 52,[356, 340, 21, 345, 355, 10, 64],⟨areaIndex (2,4,8),true,(2533/20000)⟩⟩,
   .regular ⟨.polynomial 53,[4, 1, 346],⟨areaIndex (0,3,4),true,(91807/250000)⟩⟩, .regular ⟨.polynomial 55,[57, 18, 355],⟨areaIndex (1,2,4),true,(177569/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(177569/500000)⟩, ⟨areaIndex (0,3,4),true,(91807/250000)⟩, ⟨areaIndex (2,4,8),true,(2533/20000)⟩,
   ⟨areaIndex (0,4,8),true,(67421/500000)⟩, ⟨areaIndex (4,7,9),true,(182783/1000000)⟩, ⟨areaIndex (2,3,8),true,(147463/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(69693/500000)⟩, ⟨areaIndex (3,5,7),true,(86751/500000)⟩, ⟨areaIndex (0,1,4),true,(55983/500000)⟩,
   ⟨areaIndex (2,3,7),true,(145991/1000000)⟩, ⟨areaIndex (1,7,9),true,(10111/100000)⟩, ⟨areaIndex (1,5,7),true,(25997/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 64,[363, 10, 57],⟨areaIndex (1,8,9),true,(161603/500000)⟩⟩, .regular ⟨.polynomial 17,[6, 3, 349],⟨areaIndex (2,3,4),true,(367113/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[350, 348, 15],⟨areaIndex (3,4,5),true,(17703/62500)⟩⟩, .regular ⟨.polynomial 18,[351, 20, 346],⟨areaIndex (3,4,9),true,(306299/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[38],⟨areaIndex (0,3,4),false,(69331/100000)⟩⟩, .regular ⟨.polynomial 20,[40],⟨areaIndex (0,1,4),false,(149243/500000)⟩⟩,
   .regular ⟨.polynomial 20,[14],⟨areaIndex (1,3,4),false,(444017/500000)⟩⟩, .regular ⟨.polynomial 21,[19],⟨areaIndex (3,4,9),false,(326111/500000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(286919/500000)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (3,5,9),false,(596889/1000000)⟩⟩,
   .support 56 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [38, 57] ⟨areaIndex (1,2,3),true,(27349/200000)⟩, .regular ⟨.polynomial 24,[8],⟨areaIndex (2,3,5),false,(44797/62500)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(44797/62500)⟩, ⟨areaIndex (1,2,3),true,(27349/200000)⟩, ⟨areaIndex (3,5,9),false,(596889/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(286919/500000)⟩, ⟨areaIndex (3,4,9),false,(326111/500000)⟩, ⟨areaIndex (1,3,4),false,(444017/500000)⟩,
   ⟨areaIndex (0,1,4),false,(149243/500000)⟩, ⟨areaIndex (0,3,4),false,(69331/100000)⟩, ⟨areaIndex (3,4,9),true,(306299/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(17703/62500)⟩, ⟨areaIndex (2,3,4),true,(367113/1000000)⟩, ⟨areaIndex (1,8,9),true,(161603/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 25,[10],⟨areaIndex (2,4,5),false,(632887/1000000)⟩⟩, .regular ⟨.polynomial 25,[39],⟨areaIndex (2,3,4),false,(169169/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[355, 23, 399, 402, 396, 40, 11],⟨areaIndex (4,5,7),true,(68703/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[356, 24, 400, 403, 53, 40, 361],⟨areaIndex (5,7,8),true,(124789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,5, false⟩,[11, 364, 19, 22, 37, 4, 3],⟨areaIndex (2,5,8),false,(292839/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[65, 74, 394, 57, 410, 45, 389],⟨areaIndex (1,2,7),true,(1901/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[353, 374, 37, 0, 17, 57, 361],⟨areaIndex (7,8,9),true,(129579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[12, 367, 33, 46, 37, 15],⟨areaIndex (3,8,9),true,(120717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[353, 27, 31, 389, 392, 378, 44],⟨areaIndex (2,7,9),true,(2807/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[68, 72, 384, 390, 29, 22, 24],⟨areaIndex (0,4,7),true,(156357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[69, 73, 385, 391, 57, 36],⟨areaIndex (1,4,7),true,(140613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[353, 365, 33, 34, 58, 20, 19],⟨areaIndex (3,4,7),true,(163239/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(163239/500000)⟩, ⟨areaIndex (1,4,7),true,(140613/1000000)⟩, ⟨areaIndex (0,4,7),true,(156357/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(2807/25000)⟩, ⟨areaIndex (3,8,9),true,(120717/1000000)⟩, ⟨areaIndex (7,8,9),true,(129579/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(1901/15625)⟩, ⟨areaIndex (2,5,8),false,(292839/500000)⟩, ⟨areaIndex (5,7,8),true,(124789/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(68703/500000)⟩, ⟨areaIndex (2,3,4),false,(169169/250000)⟩, ⟨areaIndex (2,4,5),false,(632887/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[354, 366, 34, 35, 51, 370, 4],⟨areaIndex (3,7,8),true,(58191/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[355, 367, 35, 36, 39, 38, 368],⟨areaIndex (4,7,8),true,(6367/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[71, 7, 36, 389, 416, 64, 56],⟨areaIndex (0,5,7),true,(127901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[13, 375, 29, 32, 414, 365, 364],⟨areaIndex (0,8,9),false,(728987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[14, 376, 30, 33, 17, 21],⟨areaIndex (1,3,8),false,(72623/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[15, 377, 31, 34, 29, 64],⟨areaIndex (1,4,8),true,(180107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[16, 378, 32, 35, 402, 362, 361],⟨areaIndex (1,8,9),false,(90373/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[17, 379, 33, 36, 57, 28],⟨areaIndex (4,5,8),true,(1949/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[20, 39, 386, 41, 425, 66, 422],⟨areaIndex (0,1,7),true,(60363/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[20, 18, 387, 389, 391, 29, 49],⟨areaIndex (3,7,9),true,(28827/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[17, 18, 71, 388, 22, 380],⟨areaIndex (3,5,7),false,(461917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[362, 3, 381, 383, 420, 13, 8],⟨areaIndex (0,7,8),true,(54429/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(54429/500000)⟩, ⟨areaIndex (3,5,7),false,(461917/1000000)⟩, ⟨areaIndex (3,7,9),true,(28827/200000)⟩,
   ⟨areaIndex (0,1,7),true,(60363/500000)⟩, ⟨areaIndex (4,5,8),true,(1949/20000)⟩, ⟨areaIndex (1,8,9),false,(90373/125000)⟩,
   ⟨areaIndex (1,4,8),true,(180107/1000000)⟩, ⟨areaIndex (1,3,8),false,(72623/125000)⟩, ⟨areaIndex (0,8,9),false,(728987/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(127901/1000000)⟩, ⟨areaIndex (4,7,8),true,(6367/62500)⟩, ⟨areaIndex (3,7,8),true,(58191/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[363, 4, 382, 384, 394, 72, 60],⟨areaIndex (2,8,9),true,(35683/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[29, 380, 17, 385, 57, 419, 67],⟨areaIndex (0,5,8),true,(70437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[30, 381, 18, 386, 47, 394, 17],⟨areaIndex (2,7,8),true,(20661/200000)⟩⟩, .support 28 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [63, 26] ⟨areaIndex (2,4,9),true,(39243/200000)⟩,
   .regular ⟨.polynomial 29,[403, 14],⟨areaIndex (1,3,4),true,(350861/500000)⟩⟩, .regular ⟨.polynomial 30,[8, 426, 410],⟨areaIndex (0,1,3),true,(153363/500000)⟩⟩,
   .regular ⟨.polynomial 31,[430, 20, 398],⟨areaIndex (0,2,4),true,(342357/1000000)⟩⟩, .regular ⟨.polynomial 32,[428, 420, 9],⟨areaIndex (0,3,9),true,(66027/200000)⟩⟩,
   .regular ⟨.polynomial 33,[22, 421, 48],⟨areaIndex (0,4,9),true,(21607/50000)⟩⟩, .regular ⟨.polynomial 34,[18, 422, 387],⟨areaIndex (0,5,9),true,(313901/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[28, 23, 402],⟨areaIndex (1,2,4),true,(355277/1000000)⟩⟩, .regular ⟨.polynomial 37,[29, 410, 8],⟨areaIndex (1,2,8),true,(317969/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(317969/1000000)⟩, ⟨areaIndex (1,2,4),true,(355277/1000000)⟩, ⟨areaIndex (0,5,9),true,(313901/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(21607/50000)⟩, ⟨areaIndex (0,3,9),true,(66027/200000)⟩, ⟨areaIndex (0,2,4),true,(342357/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(153363/500000)⟩, ⟨areaIndex (1,3,4),true,(350861/500000)⟩, ⟨areaIndex (2,4,9),true,(39243/200000)⟩,
   ⟨areaIndex (2,7,8),true,(20661/200000)⟩, ⟨areaIndex (0,5,8),true,(70437/500000)⟩, ⟨areaIndex (2,8,9),true,(35683/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 38,[417, 411, 23],⟨areaIndex (1,3,8),true,(151191/500000)⟩⟩, .regular ⟨.polynomial 40,[405, 403, 34],⟨areaIndex (2,4,5),true,(161703/500000)⟩⟩,
   .regular ⟨.polynomial 66,[404, 11, 34],⟨areaIndex (2,5,8),true,(160547/500000)⟩⟩, .regular ⟨.polynomial 41,[405, 30, 393],⟨areaIndex (2,5,9),true,(7457/25000)⟩⟩,
   .regular ⟨.polynomial 57,[400, 398, 20],⟨areaIndex (3,4,5),true,(5669/20000)⟩⟩, .regular ⟨.polynomial 42,[401, 33, 396],⟨areaIndex (3,4,9),true,(306717/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[447, 436, 444, 11, 48],⟨areaIndex (0,2,5),true,(27129/200000)⟩⟩, .regular ⟨.polynomial 44,[13, 437, 445, 56, 49],⟨areaIndex (0,3,5),true,(41997/200000)⟩⟩,
   .regular ⟨.polynomial 2,[15, 419, 425, 26, 27],⟨areaIndex (1,4,7),true,(141157/1000000)⟩⟩, .regular ⟨.polynomial 3,[46, 3, 16, 415, 43],⟨areaIndex (1,3,9),true,(19803/125000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 4, 0, 406, 51],⟨areaIndex (3,8,9),true,(12103/100000)⟩⟩, .regular ⟨.polynomial 46,[418, 5, 417, 6, 45],⟨areaIndex (3,5,9),true,(228473/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(228473/1000000)⟩, ⟨areaIndex (3,8,9),true,(12103/100000)⟩, ⟨areaIndex (1,3,9),true,(19803/125000)⟩,
   ⟨areaIndex (1,4,7),true,(141157/1000000)⟩, ⟨areaIndex (0,3,5),true,(41997/200000)⟩, ⟨areaIndex (0,2,5),true,(27129/200000)⟩,
   ⟨areaIndex (3,4,9),true,(306717/1000000)⟩, ⟨areaIndex (3,4,5),true,(5669/20000)⟩, ⟨areaIndex (2,5,9),true,(7457/25000)⟩,
   ⟨areaIndex (2,5,8),true,(160547/500000)⟩, ⟨areaIndex (2,4,5),true,(161703/500000)⟩, ⟨areaIndex (1,3,8),true,(151191/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 6,[68, 7, 442, 19, 55],⟨areaIndex (1,4,5),true,(2186/15625)⟩⟩, .regular ⟨.polynomial 59,[14, 409, 20, 63, 47],⟨areaIndex (1,4,8),true,(36033/200000)⟩⟩,
   .regular ⟨.polynomial 60,[12, 410, 64, 9, 48],⟨areaIndex (4,5,8),true,(97499/1000000)⟩⟩, .regular ⟨.polynomial 61,[13, 9, 23, 10, 49],⟨areaIndex (4,5,9),true,(228781/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[11, 31, 446, 433, 8, 7, 59],⟨areaIndex (1,5,7),true,(13073/125000)⟩⟩, .regular ⟨.polynomial 63,[11, 47, 25, 434, 423, 8, 51],⟨areaIndex (1,7,9),true,(101513/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[25, 45, 12, 48, 8, 422, 397],⟨areaIndex (2,3,7),true,(73151/500000)⟩⟩, .regular ⟨.polynomial 48,[6, 452, 449, 436, 457, 43, 32],⟨areaIndex (0,1,4),true,(112623/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 453, 450, 437, 458, 44, 62],⟨areaIndex (3,5,7),true,(174287/1000000)⟩⟩, .regular ⟨.polynomial 49,[451, 10, 23, 417, 24, 415, 60],⟨areaIndex (0,3,8),true,(140523/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[20, 11, 18, 418, 30, 416, 61],⟨areaIndex (2,3,8),true,(148351/1000000)⟩⟩, .regular ⟨.polynomial 14,[11, 427, 19, 47, 429, 56, 59],⟨areaIndex (4,7,9),true,(183339/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(183339/1000000)⟩, ⟨areaIndex (2,3,8),true,(148351/1000000)⟩, ⟨areaIndex (0,3,8),true,(140523/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(174287/1000000)⟩, ⟨areaIndex (0,1,4),true,(112623/1000000)⟩, ⟨areaIndex (2,3,7),true,(73151/500000)⟩,
   ⟨areaIndex (1,7,9),true,(101513/1000000)⟩, ⟨areaIndex (1,5,7),true,(13073/125000)⟩, ⟨areaIndex (4,5,9),true,(228781/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(97499/1000000)⟩, ⟨areaIndex (1,4,8),true,(36033/200000)⟩, ⟨areaIndex (1,4,5),true,(2186/15625)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 51,[16, 415, 26, 420, 28, 9, 62],⟨areaIndex (0,4,8),true,(135551/1000000)⟩⟩, .regular ⟨.polynomial 52,[432, 416, 21, 421, 431, 10, 63],⟨areaIndex (2,4,8),true,(12681/100000)⟩⟩,
   .regular ⟨.polynomial 53,[4, 1, 422],⟨areaIndex (0,3,4),true,(184537/500000)⟩⟩, .regular ⟨.polynomial 55,[57, 18, 431],⟨areaIndex (1,2,4),true,(355821/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[439, 10, 57],⟨areaIndex (1,8,9),true,(81023/250000)⟩⟩, .regular ⟨.polynomial 17,[6, 3, 425],⟨areaIndex (2,3,4),true,(368161/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[426, 424, 15],⟨areaIndex (3,4,5),true,(283499/1000000)⟩⟩, .regular ⟨.polynomial 18,[427, 20, 422],⟨areaIndex (3,4,9),true,(30703/100000)⟩⟩,
   .regular ⟨.polynomial 19,[38],⟨areaIndex (0,3,4),false,(346637/500000)⟩⟩, .regular ⟨.polynomial 20,[40],⟨areaIndex (0,1,4),false,(149139/500000)⟩⟩,
   .regular ⟨.polynomial 20,[14],⟨areaIndex (1,3,4),false,(887377/1000000)⟩⟩, .regular ⟨.polynomial 21,[19],⟨areaIndex (3,4,9),false,(162839/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(162839/250000)⟩, ⟨areaIndex (1,3,4),false,(887377/1000000)⟩, ⟨areaIndex (0,1,4),false,(149139/500000)⟩,
   ⟨areaIndex (0,3,4),false,(346637/500000)⟩, ⟨areaIndex (3,4,9),true,(30703/100000)⟩, ⟨areaIndex (3,4,5),true,(283499/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(368161/1000000)⟩, ⟨areaIndex (1,8,9),true,(81023/250000)⟩, ⟨areaIndex (1,2,4),true,(355821/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(184537/500000)⟩, ⟨areaIndex (2,4,8),true,(12681/100000)⟩, ⟨areaIndex (0,4,8),true,(135551/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(573107/1000000)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (3,5,9),false,(298319/500000)⟩⟩,
   .support 56 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [38, 57] ⟨areaIndex (1,2,3),true,(137387/1000000)⟩, .regular ⟨.polynomial 24,[8],⟨areaIndex (2,3,5),false,(716501/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[10],⟨areaIndex (2,4,5),false,(631839/1000000)⟩⟩, .regular ⟨.polynomial 25,[39],⟨areaIndex (2,3,4),false,(338297/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[431, 23, 475, 478, 472, 40, 11],⟨areaIndex (4,5,7),true,(137441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[432, 24, 476, 479, 53, 40, 437],⟨areaIndex (5,7,8),true,(25007/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,5, false⟩,[11, 440, 19, 22, 37, 4, 3],⟨areaIndex (2,5,8),false,(585029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[65, 74, 470, 57, 486, 45, 465],⟨areaIndex (1,2,7),true,(1217/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[429, 450, 37, 0, 17, 57, 437],⟨areaIndex (7,8,9),true,(129747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[12, 443, 33, 46, 37, 15],⟨areaIndex (3,8,9),true,(60613/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(60613/500000)⟩, ⟨areaIndex (7,8,9),true,(129747/1000000)⟩, ⟨areaIndex (1,2,7),true,(1217/10000)⟩,
   ⟨areaIndex (2,5,8),false,(585029/1000000)⟩, ⟨areaIndex (5,7,8),true,(25007/200000)⟩, ⟨areaIndex (4,5,7),true,(137441/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(338297/500000)⟩, ⟨areaIndex (2,4,5),false,(631839/1000000)⟩, ⟨areaIndex (2,3,5),false,(716501/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(137387/1000000)⟩, ⟨areaIndex (3,5,9),false,(298319/500000)⟩, ⟨areaIndex (4,5,9),false,(573107/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[67, 71, 459, 465, 28, 21, 23],⟨areaIndex (0,4,7),true,(4917/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[68, 72, 460, 466, 56, 35],⟨areaIndex (1,4,7),true,(70583/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[428, 440, 32, 33, 57, 19, 18],⟨areaIndex (3,4,7),true,(40849/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[429, 441, 33, 34, 50, 445, 3],⟨areaIndex (3,7,8),true,(4659/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[430, 442, 34, 35, 38, 37, 443],⟨areaIndex (4,7,8),true,(25491/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[70, 6, 35, 464, 491, 63, 55],⟨areaIndex (0,5,7),true,(128137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[12, 450, 28, 31, 489, 440, 439],⟨areaIndex (0,8,9),false,(364473/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[13, 451, 29, 32, 16, 20],⟨areaIndex (1,3,8),false,(116041/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[14, 452, 30, 33, 28, 63],⟨areaIndex (1,4,8),true,(45107/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[15, 453, 31, 34, 477, 437, 436],⟨areaIndex (1,8,9),false,(361459/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[16, 454, 32, 35, 56, 27],⟨areaIndex (4,5,8),true,(97587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[19, 38, 461, 40, 500, 65, 497],⟨areaIndex (0,1,7),true,(120741/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(120741/1000000)⟩, ⟨areaIndex (4,5,8),true,(97587/1000000)⟩, ⟨areaIndex (1,8,9),false,(361459/500000)⟩,
   ⟨areaIndex (1,4,8),true,(45107/250000)⟩, ⟨areaIndex (1,3,8),false,(116041/200000)⟩, ⟨areaIndex (0,8,9),false,(364473/500000)⟩,
   ⟨areaIndex (0,5,7),true,(128137/1000000)⟩, ⟨areaIndex (4,7,8),true,(25491/250000)⟩, ⟨areaIndex (3,7,8),true,(4659/40000)⟩,
   ⟨areaIndex (3,4,7),true,(40849/125000)⟩, ⟨areaIndex (1,4,7),true,(70583/500000)⟩, ⟨areaIndex (0,4,7),true,(4917/31250)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[19, 17, 462, 464, 466, 28, 48],⟨areaIndex (3,7,9),true,(144443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[16, 17, 70, 463, 21, 455],⟨areaIndex (3,5,7),false,(230649/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[437, 3, 456, 458, 495, 13, 8],⟨areaIndex (0,7,8),true,(21811/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[438, 4, 457, 459, 469, 71, 59],⟨areaIndex (2,8,9),true,(14279/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[28, 455, 16, 460, 56, 494, 66],⟨areaIndex (0,5,8),true,(141243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[29, 456, 17, 461, 46, 469, 92],⟨areaIndex (2,7,8),true,(103363/1000000)⟩⟩,
   .support 28 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [62, 25] ⟨areaIndex (2,4,9),true,(39277/200000)⟩, .regular ⟨.polynomial 29,[478, 14],⟨areaIndex (1,3,4),true,(350907/500000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 501, 485],⟨areaIndex (0,1,3),true,(306741/1000000)⟩⟩, .regular ⟨.polynomial 31,[505, 20, 473],⟨areaIndex (0,2,4),true,(21459/62500)⟩⟩,
   .regular ⟨.polynomial 32,[503, 495, 9],⟨areaIndex (0,3,9),true,(330443/1000000)⟩⟩, .regular ⟨.polynomial 33,[22, 496, 47],⟨areaIndex (0,4,9),true,(433683/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(433683/1000000)⟩, ⟨areaIndex (0,3,9),true,(330443/1000000)⟩, ⟨areaIndex (0,2,4),true,(21459/62500)⟩,
   ⟨areaIndex (0,1,3),true,(306741/1000000)⟩, ⟨areaIndex (1,3,4),true,(350907/500000)⟩, ⟨areaIndex (2,4,9),true,(39277/200000)⟩,
   ⟨areaIndex (2,7,8),true,(103363/1000000)⟩, ⟨areaIndex (0,5,8),true,(141243/1000000)⟩, ⟨areaIndex (2,8,9),true,(14279/100000)⟩,
   ⟨areaIndex (0,7,8),true,(21811/200000)⟩, ⟨areaIndex (3,5,7),false,(230649/500000)⟩, ⟨areaIndex (3,7,9),true,(144443/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 34,[18, 497, 462],⟨areaIndex (0,5,9),true,(314137/1000000)⟩⟩, .regular ⟨.polynomial 36,[27, 23, 477],⟨areaIndex (1,2,4),true,(177933/500000)⟩⟩,
   .regular ⟨.polynomial 37,[28, 485, 8],⟨areaIndex (1,2,8),true,(318063/1000000)⟩⟩, .regular ⟨.polynomial 38,[492, 486, 23],⟨areaIndex (1,3,8),true,(12099/40000)⟩⟩,
   .regular ⟨.polynomial 40,[480, 478, 33],⟨areaIndex (2,4,5),true,(323441/1000000)⟩⟩, .regular ⟨.polynomial 66,[479, 11, 33],⟨areaIndex (2,5,8),true,(160699/500000)⟩⟩,
   .regular ⟨.polynomial 57,[474, 472, 19],⟨areaIndex (3,4,5),true,(283587/1000000)⟩⟩, .regular ⟨.polynomial 42,[475, 31, 470],⟨areaIndex (3,4,9),true,(153613/500000)⟩⟩,
   .regular ⟨.polynomial 43,[521, 510, 518, 10, 46],⟨areaIndex (0,2,5),true,(136047/1000000)⟩⟩, .regular ⟨.polynomial 44,[12, 511, 519, 54, 47],⟨areaIndex (0,3,5),true,(26339/125000)⟩⟩,
   .regular ⟨.polynomial 2,[14, 493, 499, 25, 26],⟨areaIndex (1,4,7),true,(35353/250000)⟩⟩, .regular ⟨.polynomial 3,[44, 3, 15, 489, 41],⟨areaIndex (1,3,9),true,(3177/20000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(3177/20000)⟩, ⟨areaIndex (1,4,7),true,(35353/250000)⟩, ⟨areaIndex (0,3,5),true,(26339/125000)⟩,
   ⟨areaIndex (0,2,5),true,(136047/1000000)⟩, ⟨areaIndex (3,4,9),true,(153613/500000)⟩, ⟨areaIndex (3,4,5),true,(283587/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(160699/500000)⟩, ⟨areaIndex (2,4,5),true,(323441/1000000)⟩, ⟨areaIndex (1,3,8),true,(12099/40000)⟩,
   ⟨areaIndex (1,2,8),true,(318063/1000000)⟩, ⟨areaIndex (1,2,4),true,(177933/500000)⟩, ⟨areaIndex (0,5,9),true,(314137/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 45,[8, 4, 0, 480, 49],⟨areaIndex (3,8,9),true,(12137/100000)⟩⟩, .regular ⟨.polynomial 46,[492, 5, 491, 6, 43],⟨areaIndex (3,5,9),true,(114417/500000)⟩⟩,
   .regular ⟨.polynomial 6,[66, 7, 516, 18, 53],⟨areaIndex (1,4,5),true,(70107/500000)⟩⟩, .regular ⟨.polynomial 59,[13, 483, 19, 61, 45],⟨areaIndex (1,4,8),true,(180451/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[11, 484, 62, 9, 46],⟨areaIndex (4,5,8),true,(97609/1000000)⟩⟩, .regular ⟨.polynomial 61,[12, 9, 22, 10, 47],⟨areaIndex (4,5,9),true,(229179/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[11, 30, 520, 507, 8, 7, 57],⟨areaIndex (1,5,7),true,(20969/200000)⟩⟩, .regular ⟨.polynomial 63,[11, 45, 24, 508, 497, 8, 49],⟨areaIndex (1,7,9),true,(25423/250000)⟩⟩,
   .regular ⟨.polynomial 13,[24, 119, 12, 46, 8, 496, 471],⟨areaIndex (2,3,7),true,(3661/25000)⟩⟩, .regular ⟨.polynomial 48,[6, 526, 523, 510, 531, 42, 31],⟨areaIndex (0,1,4),true,(1129/10000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 527, 524, 511, 532, 43, 60],⟨areaIndex (3,5,7),true,(43651/250000)⟩⟩, .regular ⟨.polynomial 49,[525, 10, 22, 491, 23, 489, 58],⟨areaIndex (0,3,8),true,(70523/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(70523/500000)⟩, ⟨areaIndex (3,5,7),true,(43651/250000)⟩, ⟨areaIndex (0,1,4),true,(1129/10000)⟩,
   ⟨areaIndex (2,3,7),true,(3661/25000)⟩, ⟨areaIndex (1,7,9),true,(25423/250000)⟩, ⟨areaIndex (1,5,7),true,(20969/200000)⟩,
   ⟨areaIndex (4,5,9),true,(229179/1000000)⟩, ⟨areaIndex (4,5,8),true,(97609/1000000)⟩, ⟨areaIndex (1,4,8),true,(180451/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(70107/500000)⟩, ⟨areaIndex (3,5,9),true,(114417/500000)⟩, ⟨areaIndex (3,8,9),true,(12137/100000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 50,[19, 11, 92, 492, 29, 490, 59],⟨areaIndex (2,3,8),true,(148767/1000000)⟩⟩, .regular ⟨.polynomial 14,[11, 501, 93, 46, 503, 54, 57],⟨areaIndex (4,7,9),true,(36717/200000)⟩⟩,
   .regular ⟨.polynomial 51,[16, 489, 25, 494, 27, 9, 60],⟨areaIndex (0,4,8),true,(135869/1000000)⟩⟩, .regular ⟨.polynomial 52,[506, 490, 95, 495, 505, 10, 61],⟨areaIndex (2,4,8),true,(126881/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[4, 1, 496],⟨areaIndex (0,3,4),true,(73983/200000)⟩⟩, .regular ⟨.polynomial 55,[55, 18, 505],⟨areaIndex (1,2,4),true,(22257/62500)⟩⟩,
   .regular ⟨.polynomial 64,[513, 10, 55],⟨areaIndex (1,8,9),true,(324439/1000000)⟩⟩, .regular ⟨.polynomial 17,[6, 3, 499],⟨areaIndex (2,3,4),true,(46081/125000)⟩⟩,
   .regular ⟨.polynomial 65,[500, 498, 15],⟨areaIndex (3,4,5),true,(283609/1000000)⟩⟩, .regular ⟨.polynomial 18,[501, 20, 496],⟨areaIndex (3,4,9),true,(30737/100000)⟩⟩,
   .regular ⟨.polynomial 19,[37],⟨areaIndex (0,3,4),false,(693259/1000000)⟩⟩, .regular ⟨.polynomial 20,[39],⟨areaIndex (0,1,4),false,(149093/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(149093/500000)⟩, ⟨areaIndex (0,3,4),false,(693259/1000000)⟩, ⟨areaIndex (3,4,9),true,(30737/100000)⟩,
   ⟨areaIndex (3,4,5),true,(283609/1000000)⟩, ⟨areaIndex (2,3,4),true,(46081/125000)⟩, ⟨areaIndex (1,8,9),true,(324439/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(22257/62500)⟩, ⟨areaIndex (0,3,4),true,(73983/200000)⟩, ⟨areaIndex (2,4,8),true,(126881/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(135869/1000000)⟩, ⟨areaIndex (4,7,9),true,(36717/200000)⟩, ⟨areaIndex (2,3,8),true,(148767/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 20,[14],⟨areaIndex (1,3,4),false,(8871/10000)⟩⟩, .regular ⟨.polynomial 21,[19],⟨areaIndex (3,4,9),false,(325479/500000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(572767/1000000)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (3,5,9),false,(37283/62500)⟩⟩,
   .support 56 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [37, 56] ⟨areaIndex (1,2,3),true,(13767/100000)⟩, .regular ⟨.polynomial 24,[8],⟨areaIndex (2,3,5),false,(716391/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[10],⟨areaIndex (2,4,5),false,(78919/125000)⟩⟩, .regular ⟨.polynomial 25,[38],⟨areaIndex (2,3,4),false,(676559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[505, 23, 549, 552, 546, 39, 11],⟨areaIndex (4,5,7),true,(8591/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[506, 24, 550, 553, 52, 39, 511],⟨areaIndex (5,7,8),true,(7821/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,5, false⟩,[11, 514, 19, 22, 37, 4, 3],⟨areaIndex (2,5,8),false,(18273/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[64, 72, 544, 56, 560, 44, 539],⟨areaIndex (1,2,7),true,(121713/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(121713/1000000)⟩, ⟨areaIndex (2,5,8),false,(18273/31250)⟩, ⟨areaIndex (5,7,8),true,(7821/62500)⟩,
   ⟨areaIndex (4,5,7),true,(8591/62500)⟩, ⟨areaIndex (2,3,4),false,(676559/1000000)⟩, ⟨areaIndex (2,4,5),false,(78919/125000)⟩,
   ⟨areaIndex (2,3,5),false,(716391/1000000)⟩, ⟨areaIndex (1,2,3),true,(13767/100000)⟩, ⟨areaIndex (3,5,9),false,(37283/62500)⟩,
   ⟨areaIndex (4,5,9),false,(572767/1000000)⟩, ⟨areaIndex (3,4,9),false,(325479/500000)⟩, ⟨areaIndex (1,3,4),false,(8871/10000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[503, 524, 37, 0, 17, 56, 511],⟨areaIndex (7,8,9),true,(25963/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[12, 517, 33, 45, 37, 15],⟨areaIndex (3,8,9),true,(121457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[66, 70, 533, 539, 28, 21, 23],⟨areaIndex (0,4,7),true,(78889/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[67, 71, 534, 540, 55, 35],⟨areaIndex (1,4,7),true,(17677/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[502, 514, 32, 33, 56, 19, 18],⟨areaIndex (3,4,7),true,(81733/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[503, 515, 33, 34, 49, 519, 3],⟨areaIndex (3,7,8),true,(116517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[504, 516, 34, 35, 38, 37, 517],⟨areaIndex (4,7,8),true,(25501/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[69, 6, 35, 538, 565, 62, 54],⟨areaIndex (0,5,7),true,(64117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[12, 524, 28, 31, 563, 514, 513],⟨areaIndex (0,8,9),false,(728929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[13, 525, 29, 32, 16, 20],⟨areaIndex (1,3,8),false,(57987/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[14, 526, 30, 33, 28, 62],⟨areaIndex (1,4,8),true,(22571/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[15, 527, 31, 34, 551, 511, 510],⟨areaIndex (1,8,9),false,(72289/100000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(72289/100000)⟩, ⟨areaIndex (1,4,8),true,(22571/125000)⟩, ⟨areaIndex (1,3,8),false,(57987/100000)⟩,
   ⟨areaIndex (0,8,9),false,(728929/1000000)⟩, ⟨areaIndex (0,5,7),true,(64117/500000)⟩, ⟨areaIndex (4,7,8),true,(25501/250000)⟩,
   ⟨areaIndex (3,7,8),true,(116517/1000000)⟩, ⟨areaIndex (3,4,7),true,(81733/250000)⟩, ⟨areaIndex (1,4,7),true,(17677/125000)⟩,
   ⟨areaIndex (0,4,7),true,(78889/500000)⟩, ⟨areaIndex (3,8,9),true,(121457/1000000)⟩, ⟨areaIndex (7,8,9),true,(25963/200000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[16, 528, 32, 35, 55, 27],⟨areaIndex (4,5,8),true,(97647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[19, 38, 535, 40, 574, 64, 571],⟨areaIndex (0,1,7),true,(120747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[19, 17, 536, 538, 540, 28, 48],⟨areaIndex (3,7,9),true,(72293/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[16, 17, 69, 537, 21, 529],⟨areaIndex (3,5,7),false,(230513/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[511, 3, 530, 532, 569, 13, 8],⟨areaIndex (0,7,8),true,(109141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[512, 4, 531, 533, 543, 70, 133],⟨areaIndex (2,8,9),true,(142817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[28, 529, 16, 534, 56, 568, 65],⟨areaIndex (0,5,8),true,(14141/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[29, 530, 17, 535, 46, 543, 166],⟨areaIndex (2,7,8),true,(103389/1000000)⟩⟩,
   .support 28 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [136, 25] ⟨areaIndex (2,4,9),true,(196463/1000000)⟩, .regular ⟨.polynomial 29,[552, 14],⟨areaIndex (1,3,4),true,(350927/500000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 575, 559],⟨areaIndex (0,1,3),true,(306747/1000000)⟩⟩, .regular ⟨.polynomial 31,[579, 20, 547],⟨areaIndex (0,2,4),true,(171889/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(171889/500000)⟩, ⟨areaIndex (0,1,3),true,(306747/1000000)⟩, ⟨areaIndex (1,3,4),true,(350927/500000)⟩,
   ⟨areaIndex (2,4,9),true,(196463/1000000)⟩, ⟨areaIndex (2,7,8),true,(103389/1000000)⟩, ⟨areaIndex (0,5,8),true,(14141/100000)⟩,
   ⟨areaIndex (2,8,9),true,(142817/1000000)⟩, ⟨areaIndex (0,7,8),true,(109141/1000000)⟩, ⟨areaIndex (3,5,7),false,(230513/500000)⟩,
   ⟨areaIndex (3,7,9),true,(72293/500000)⟩, ⟨areaIndex (0,1,7),true,(120747/1000000)⟩, ⟨areaIndex (4,5,8),true,(97647/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 32,[577, 569, 9],⟨areaIndex (0,3,9),true,(165293/500000)⟩⟩, .regular ⟨.polynomial 33,[22, 570, 47],⟨areaIndex (0,4,9),true,(434363/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[18, 571, 536],⟨areaIndex (0,5,9),true,(157117/500000)⟩⟩, .regular ⟨.polynomial 36,[27, 23, 551],⟨areaIndex (1,2,4),true,(356129/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[28, 559, 8],⟨areaIndex (1,2,8),true,(159051/500000)⟩⟩, .regular ⟨.polynomial 38,[566, 560, 23],⟨areaIndex (1,3,8),true,(302517/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[554, 552, 33],⟨areaIndex (2,4,5),true,(5054/15625)⟩⟩, .regular ⟨.polynomial 66,[553, 11, 33],⟨areaIndex (2,5,8),true,(12861/40000)⟩⟩,
   .regular ⟨.polynomial 57,[548, 546, 19],⟨areaIndex (3,4,5),true,(283647/1000000)⟩⟩, .regular ⟨.polynomial 42,[549, 31, 544],⟨areaIndex (3,4,9),true,(307457/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[595, 584, 592, 10, 46],⟨areaIndex (0,2,5),true,(4257/31250)⟩⟩, .regular ⟨.polynomial 44,[12, 585, 593, 54, 47],⟨areaIndex (0,3,5),true,(211041/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(211041/1000000)⟩, ⟨areaIndex (0,2,5),true,(4257/31250)⟩, ⟨areaIndex (3,4,9),true,(307457/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(283647/1000000)⟩, ⟨areaIndex (2,5,8),true,(12861/40000)⟩, ⟨areaIndex (2,4,5),true,(5054/15625)⟩,
   ⟨areaIndex (1,3,8),true,(302517/1000000)⟩, ⟨areaIndex (1,2,8),true,(159051/500000)⟩, ⟨areaIndex (1,2,4),true,(356129/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(157117/500000)⟩, ⟨areaIndex (0,4,9),true,(434363/1000000)⟩, ⟨areaIndex (0,3,9),true,(165293/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 2,[14, 567, 573, 25, 26],⟨areaIndex (1,4,7),true,(141523/1000000)⟩⟩, .regular ⟨.polynomial 3,[44, 3, 15, 563, 41],⟨areaIndex (1,3,9),true,(497/3125)⟩⟩,
   .regular ⟨.polynomial 45,[8, 4, 0, 554, 49],⟨areaIndex (3,8,9),true,(121521/1000000)⟩⟩, .regular ⟨.polynomial 46,[566, 5, 565, 6, 43],⟨areaIndex (3,5,9),true,(228997/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[66, 7, 590, 18, 53],⟨areaIndex (1,4,5),true,(70173/500000)⟩⟩, .regular ⟨.polynomial 59,[13, 557, 19, 61, 45],⟨areaIndex (1,4,8),true,(90289/500000)⟩⟩,
   .regular ⟨.polynomial 60,[11, 558, 62, 9, 46],⟨areaIndex (4,5,8),true,(97657/1000000)⟩⟩, .regular ⟨.polynomial 61,[12, 9, 22, 10, 47],⟨areaIndex (4,5,9),true,(229359/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[11, 30, 594, 581, 8, 7, 57],⟨areaIndex (1,5,7),true,(104961/1000000)⟩⟩, .regular ⟨.polynomial 63,[11, 45, 24, 582, 571, 8, 49],⟨areaIndex (1,7,9),true,(101771/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[24, 193, 12, 46, 8, 570, 545],⟨areaIndex (2,3,7),true,(293/2000)⟩⟩, .regular ⟨.polynomial 48,[6, 600, 597, 584, 605, 42, 31],⟨areaIndex (0,1,4),true,(113021/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(113021/1000000)⟩, ⟨areaIndex (2,3,7),true,(293/2000)⟩, ⟨areaIndex (1,7,9),true,(101771/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(104961/1000000)⟩, ⟨areaIndex (4,5,9),true,(229359/1000000)⟩, ⟨areaIndex (4,5,8),true,(97657/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(90289/500000)⟩, ⟨areaIndex (1,4,5),true,(70173/500000)⟩, ⟨areaIndex (3,5,9),true,(228997/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(121521/1000000)⟩, ⟨areaIndex (1,3,9),true,(497/3125)⟩, ⟨areaIndex (1,4,7),true,(141523/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 48,[7, 601, 598, 585, 606, 43, 60],⟨areaIndex (3,5,7),true,(87371/500000)⟩⟩, .regular ⟨.polynomial 49,[599, 10, 22, 565, 23, 563, 58],⟨areaIndex (0,3,8),true,(883/6250)⟩⟩,
   .regular ⟨.polynomial 50,[19, 11, 166, 566, 29, 564, 59],⟨areaIndex (2,3,8),true,(148957/1000000)⟩⟩, .regular ⟨.polynomial 14,[11, 575, 167, 46, 577, 54, 57],⟨areaIndex (4,7,9),true,(91847/500000)⟩⟩,
   .regular ⟨.polynomial 51,[16, 563, 25, 568, 27, 9, 60],⟨areaIndex (0,4,8),true,(136011/1000000)⟩⟩, .regular ⟨.polynomial 52,[580, 564, 169, 569, 579, 10, 61],⟨areaIndex (2,4,8),true,(126911/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[4, 1, 570],⟨areaIndex (0,3,4),true,(370291/1000000)⟩⟩, .regular ⟨.polynomial 55,[55, 18, 579],⟨areaIndex (1,2,4),true,(89059/250000)⟩⟩,
   .regular ⟨.polynomial 64,[587, 10, 55],⟨areaIndex (1,8,9),true,(162293/500000)⟩⟩, .regular ⟨.polynomial 17,[6, 3, 573],⟨areaIndex (2,3,4),true,(92217/250000)⟩⟩,
   .regular ⟨.polynomial 65,[574, 572, 15],⟨areaIndex (3,4,5),true,(283657/1000000)⟩⟩, .regular ⟨.polynomial 18,[575, 20, 570],⟨areaIndex (3,4,9),true,(307521/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(307521/1000000)⟩, ⟨areaIndex (3,4,5),true,(283657/1000000)⟩, ⟨areaIndex (2,3,4),true,(92217/250000)⟩,
   ⟨areaIndex (1,8,9),true,(162293/500000)⟩, ⟨areaIndex (1,2,4),true,(89059/250000)⟩, ⟨areaIndex (0,3,4),true,(370291/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(126911/1000000)⟩, ⟨areaIndex (0,4,8),true,(136011/1000000)⟩, ⟨areaIndex (4,7,9),true,(91847/500000)⟩,
   ⟨areaIndex (2,3,8),true,(148957/1000000)⟩, ⟨areaIndex (0,3,8),true,(883/6250)⟩, ⟨areaIndex (3,5,7),true,(87371/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 19,[37],⟨areaIndex (0,3,4),false,(693253/1000000)⟩⟩, .regular ⟨.polynomial 20,[39],⟨areaIndex (0,1,4),false,(149073/500000)⟩⟩,
   .regular ⟨.polynomial 20,[14],⟨areaIndex (1,3,4),false,(886979/1000000)⟩⟩, .regular ⟨.polynomial 21,[19],⟨areaIndex (3,4,9),false,(325389/500000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(71577/125000)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (3,5,9),false,(1864/3125)⟩⟩,
   .support 56 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [37, 56] ⟨areaIndex (1,2,3),true,(137791/1000000)⟩, .regular ⟨.polynomial 24,[8],⟨areaIndex (2,3,5),false,(716343/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[10],⟨areaIndex (2,4,5),false,(157783/250000)⟩⟩, .regular ⟨.polynomial 25,[38],⟨areaIndex (2,3,4),false,(10571/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[579, 23, 623, 626, 620, 39, 11],⟨areaIndex (4,5,7),true,(137463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[580, 24, 624, 627, 52, 39, 585],⟨areaIndex (5,7,8),true,(6259/50000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(6259/50000)⟩, ⟨areaIndex (4,5,7),true,(137463/1000000)⟩, ⟨areaIndex (2,3,4),false,(10571/15625)⟩,
   ⟨areaIndex (2,4,5),false,(157783/250000)⟩, ⟨areaIndex (2,3,5),false,(716343/1000000)⟩, ⟨areaIndex (1,2,3),true,(137791/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(1864/3125)⟩, ⟨areaIndex (4,5,9),false,(71577/125000)⟩, ⟨areaIndex (3,4,9),false,(325389/500000)⟩,
   ⟨areaIndex (1,3,4),false,(886979/1000000)⟩, ⟨areaIndex (0,1,4),false,(149073/500000)⟩, ⟨areaIndex (0,3,4),false,(693253/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,5, false⟩,[11, 588, 19, 22, 37, 4, 3],⟨areaIndex (2,5,8),false,(292303/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[64, 72, 618, 56, 634, 44, 613],⟨areaIndex (1,2,7),true,(121719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[577, 598, 37, 0, 17, 56, 585],⟨areaIndex (7,8,9),true,(25969/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[12, 591, 33, 45, 37, 15],⟨areaIndex (3,8,9),true,(121559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[66, 70, 607, 613, 28, 21, 23],⟨areaIndex (0,4,7),true,(157969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[67, 71, 608, 614, 55, 35],⟨areaIndex (1,4,7),true,(5661/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[576, 588, 32, 33, 56, 19, 18],⟨areaIndex (3,4,7),true,(326993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[577, 589, 33, 34, 49, 593, 3],⟨areaIndex (3,7,8),true,(14567/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[578, 590, 34, 35, 38, 37, 591],⟨areaIndex (4,7,8),true,(51011/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[69, 6, 35, 612, 639, 62, 54],⟨areaIndex (0,5,7),true,(128277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[12, 598, 28, 31, 637, 588, 587],⟨areaIndex (0,8,9),false,(728921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[13, 599, 29, 32, 16, 20],⟨areaIndex (1,3,8),false,(23189/40000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(23189/40000)⟩, ⟨areaIndex (0,8,9),false,(728921/1000000)⟩, ⟨areaIndex (0,5,7),true,(128277/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(51011/500000)⟩, ⟨areaIndex (3,7,8),true,(14567/125000)⟩, ⟨areaIndex (3,4,7),true,(326993/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(5661/40000)⟩, ⟨areaIndex (0,4,7),true,(157969/1000000)⟩, ⟨areaIndex (3,8,9),true,(121559/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(25969/200000)⟩, ⟨areaIndex (1,2,7),true,(121719/1000000)⟩, ⟨areaIndex (2,5,8),false,(292303/500000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[14, 600, 30, 33, 28, 62],⟨areaIndex (1,4,8),true,(45157/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[15, 601, 31, 34, 625, 585, 584],⟨areaIndex (1,8,9),false,(722877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[16, 602, 32, 35, 55, 27],⟨areaIndex (4,5,8),true,(97673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[19, 38, 609, 40, 648, 64, 645],⟨areaIndex (0,1,7),true,(120749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[19, 17, 610, 612, 614, 28, 48],⟨areaIndex (3,7,9),true,(2893/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[16, 17, 69, 611, 21, 603],⟨areaIndex (3,5,7),false,(92181/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[585, 3, 604, 606, 643, 13, 8],⟨areaIndex (0,7,8),true,(109179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[586, 4, 605, 607, 617, 70, 207],⟨areaIndex (2,8,9),true,(14283/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[28, 603, 16, 608, 56, 642, 65],⟨areaIndex (0,5,8),true,(35371/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[29, 604, 17, 609, 46, 617, 240],⟨areaIndex (2,7,8),true,(517/5000)⟩⟩,
   .support 28 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [210, 25] ⟨areaIndex (2,4,9),true,(196499/1000000)⟩, .regular ⟨.polynomial 29,[626, 14],⟨areaIndex (1,3,4),true,(43867/62500)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(43867/62500)⟩, ⟨areaIndex (2,4,9),true,(196499/1000000)⟩, ⟨areaIndex (2,7,8),true,(517/5000)⟩,
   ⟨areaIndex (0,5,8),true,(35371/250000)⟩, ⟨areaIndex (2,8,9),true,(14283/100000)⟩, ⟨areaIndex (0,7,8),true,(109179/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(92181/200000)⟩, ⟨areaIndex (3,7,9),true,(2893/20000)⟩, ⟨areaIndex (0,1,7),true,(120749/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(97673/1000000)⟩, ⟨areaIndex (1,8,9),false,(722877/1000000)⟩, ⟨areaIndex (1,4,8),true,(45157/250000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 30,[8, 649, 633],⟨areaIndex (0,1,3),true,(306749/1000000)⟩⟩, .regular ⟨.polynomial 31,[653, 20, 621],⟨areaIndex (0,2,4),true,(343969/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[651, 643, 9],⟨areaIndex (0,3,9),true,(6613/20000)⟩⟩, .regular ⟨.polynomial 33,[22, 644, 47],⟨areaIndex (0,4,9),true,(434663/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[18, 645, 610],⟨areaIndex (0,5,9),true,(314277/1000000)⟩⟩, .regular ⟨.polynomial 36,[27, 23, 625],⟨areaIndex (1,2,4),true,(89061/250000)⟩⟩,
   .regular ⟨.polynomial 37,[28, 633, 8],⟨areaIndex (1,2,8),true,(318119/1000000)⟩⟩, .regular ⟨.polynomial 38,[640, 634, 23],⟨areaIndex (1,3,8),true,(37817/125000)⟩⟩,
   .regular ⟨.polynomial 40,[628, 626, 33],⟨areaIndex (2,4,5),true,(323463/1000000)⟩⟩, .regular ⟨.polynomial 66,[627, 11, 33],⟨areaIndex (2,5,8),true,(16079/50000)⟩⟩,
   .regular ⟨.polynomial 57,[622, 620, 19],⟨areaIndex (3,4,5),true,(283673/1000000)⟩⟩, .regular ⟨.polynomial 42,[623, 31, 618],⟨areaIndex (3,4,9),true,(307559/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(307559/1000000)⟩, ⟨areaIndex (3,4,5),true,(283673/1000000)⟩, ⟨areaIndex (2,5,8),true,(16079/50000)⟩,
   ⟨areaIndex (2,4,5),true,(323463/1000000)⟩, ⟨areaIndex (1,3,8),true,(37817/125000)⟩, ⟨areaIndex (1,2,8),true,(318119/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(89061/250000)⟩, ⟨areaIndex (0,5,9),true,(314277/1000000)⟩, ⟨areaIndex (0,4,9),true,(434663/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(6613/20000)⟩, ⟨areaIndex (0,2,4),true,(343969/1000000)⟩, ⟨areaIndex (0,1,3),true,(306749/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 43,[669, 658, 666, 10, 46],⟨areaIndex (0,2,5),true,(68151/500000)⟩⟩, .regular ⟨.polynomial 44,[12, 659, 667, 54, 47],⟨areaIndex (0,3,5),true,(211187/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[14, 641, 647, 25, 26],⟨areaIndex (1,4,7),true,(141571/1000000)⟩⟩, .regular ⟨.polynomial 3,[44, 3, 15, 637, 41],⟨areaIndex (1,3,9),true,(159121/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 4, 0, 628, 49],⟨areaIndex (3,8,9),true,(121587/1000000)⟩⟩, .regular ⟨.polynomial 46,[640, 5, 639, 6, 43],⟨areaIndex (3,5,9),true,(229069/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[66, 7, 664, 18, 53],⟨areaIndex (1,4,5),true,(140403/1000000)⟩⟩, .regular ⟨.polynomial 59,[13, 631, 19, 61, 45],⟨areaIndex (1,4,8),true,(22579/125000)⟩⟩,
   .regular ⟨.polynomial 60,[11, 632, 62, 9, 46],⟨areaIndex (4,5,8),true,(97677/1000000)⟩⟩, .regular ⟨.polynomial 62,[10, 29, 667, 654, 7, 6, 56],⟨areaIndex (1,5,7),true,(26253/250000)⟩⟩,
   .regular ⟨.polynomial 63,[10, 44, 23, 655, 644, 7, 48],⟨areaIndex (1,7,9),true,(50903/500000)⟩⟩, .regular ⟨.polynomial 13,[23, 266, 11, 45, 7, 643, 618],⟨areaIndex (2,3,7),true,(146527/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(146527/1000000)⟩, ⟨areaIndex (1,7,9),true,(50903/500000)⟩, ⟨areaIndex (1,5,7),true,(26253/250000)⟩,
   ⟨areaIndex (4,5,8),true,(97677/1000000)⟩, ⟨areaIndex (1,4,8),true,(22579/125000)⟩, ⟨areaIndex (1,4,5),true,(140403/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(229069/1000000)⟩, ⟨areaIndex (3,8,9),true,(121587/1000000)⟩, ⟨areaIndex (1,3,9),true,(159121/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(141571/1000000)⟩, ⟨areaIndex (0,3,5),true,(211187/1000000)⟩, ⟨areaIndex (0,2,5),true,(68151/500000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 48,[5, 673, 670, 657, 678, 41, 30],⟨areaIndex (0,1,4),true,(56537/500000)⟩⟩, .regular ⟨.polynomial 49,[671, 8, 20, 637, 21, 635, 56],⟨areaIndex (0,3,8),true,(17673/125000)⟩⟩,
   .regular ⟨.polynomial 50,[17, 9, 238, 638, 27, 636, 57],⟨areaIndex (2,3,8),true,(149041/1000000)⟩⟩, .regular ⟨.polynomial 51,[13, 634, 22, 639, 24, 6, 57],⟨areaIndex (0,4,8),true,(136073/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[651, 635, 240, 640, 650, 7, 58],⟨areaIndex (2,4,8),true,(5077/40000)⟩⟩, .regular ⟨.polynomial 55,[51, 14, 649],⟨areaIndex (1,2,4),true,(35629/100000)⟩⟩,
   .regular ⟨.polynomial 64,[657, 7, 51],⟨areaIndex (1,8,9),true,(324651/1000000)⟩⟩, .regular ⟨.polynomial 17,[4, 2, 643],⟨areaIndex (2,3,4),true,(184483/500000)⟩⟩,
   .regular ⟨.polynomial 65,[644, 642, 11],⟨areaIndex (3,4,5),true,(283677/1000000)⟩⟩, .regular ⟨.polynomial 18,[645, 16, 640],⟨areaIndex (3,4,9),true,(307587/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[33],⟨areaIndex (0,3,4),false,(693251/1000000)⟩⟩, .regular ⟨.polynomial 20,[10],⟨areaIndex (1,3,4),false,(443463/500000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(443463/500000)⟩, ⟨areaIndex (0,3,4),false,(693251/1000000)⟩, ⟨areaIndex (3,4,9),true,(307587/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(283677/1000000)⟩, ⟨areaIndex (2,3,4),true,(184483/500000)⟩, ⟨areaIndex (1,8,9),true,(324651/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(35629/100000)⟩, ⟨areaIndex (2,4,8),true,(5077/40000)⟩, ⟨areaIndex (0,4,8),true,(136073/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(149041/1000000)⟩, ⟨areaIndex (0,3,8),true,(17673/125000)⟩, ⟨areaIndex (0,1,4),true,(56537/500000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 21,[2],⟨areaIndex (4,5,9),false,(11451/20000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (3,5,9),false,(29823/50000)⟩⟩,
   .support 56 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [31, 50] ⟨areaIndex (1,2,3),true,(137843/1000000)⟩, .regular ⟨.polynomial 24,[6],⟨areaIndex (2,3,5),false,(716323/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[8],⟨areaIndex (2,4,5),false,(315517/500000)⟩⟩, .regular ⟨.polynomial 25,[32],⟨areaIndex (2,3,4),false,(676537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[647, 18, 691, 694, 688, 33, 9],⟨areaIndex (4,5,7),true,(68733/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[648, 19, 692, 695, 46, 33, 653],⟨areaIndex (5,7,8),true,(313/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,5, false⟩,[9, 656, 16, 18, 31, 4, 3],⟨areaIndex (2,5,8),false,(584549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[58, 66, 686, 50, 702, 38, 681],⟨areaIndex (1,2,7),true,(121721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[645, 666, 31, 0, 15, 50, 653],⟨areaIndex (7,8,9),true,(64929/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[11, 659, 27, 39, 31, 13],⟨areaIndex (3,8,9),true,(30401/250000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(30401/250000)⟩, ⟨areaIndex (7,8,9),true,(64929/500000)⟩, ⟨areaIndex (1,2,7),true,(121721/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(584549/1000000)⟩, ⟨areaIndex (5,7,8),true,(313/2500)⟩, ⟨areaIndex (4,5,7),true,(68733/500000)⟩,
   ⟨areaIndex (2,3,4),false,(676537/1000000)⟩, ⟨areaIndex (2,4,5),false,(315517/500000)⟩, ⟨areaIndex (2,3,5),false,(716323/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(137843/1000000)⟩, ⟨areaIndex (3,5,9),false,(29823/50000)⟩, ⟨areaIndex (4,5,9),false,(11451/20000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[60, 64, 675, 681, 48, 28],⟨areaIndex (1,4,7),true,(35393/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[643, 655, 26, 27, 49, 16, 15],⟨areaIndex (3,4,7),true,(327019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[644, 656, 27, 28, 42, 660, 2],⟨areaIndex (3,7,8),true,(1821/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[645, 657, 28, 29, 31, 30, 658],⟨areaIndex (4,7,8),true,(10203/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[62, 5, 29, 679, 706, 55, 47],⟨areaIndex (0,5,7),true,(16037/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[11, 665, 24, 26, 14, 17],⟨areaIndex (1,3,8),false,(579661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[12, 666, 25, 27, 24, 54],⟨areaIndex (1,4,8),true,(36131/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[13, 667, 26, 28, 46, 22],⟨areaIndex (4,5,8),true,(19537/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[15, 13, 674, 676, 678, 22, 38],⟨areaIndex (3,7,9),true,(72339/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[12, 13, 59, 675, 17, 667],⟨areaIndex (3,5,7),false,(460853/1000000)⟩⟩,
   .support 28 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [270, 17] ⟨areaIndex (2,4,9),true,(98257/500000)⟩, .regular ⟨.polynomial 29,[686, 7],⟨areaIndex (1,3,4),true,(17547/25000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(17547/25000)⟩, ⟨areaIndex (2,4,9),true,(98257/500000)⟩, ⟨areaIndex (3,5,7),false,(460853/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(72339/500000)⟩, ⟨areaIndex (4,5,8),true,(19537/200000)⟩, ⟨areaIndex (1,4,8),true,(36131/200000)⟩,
   ⟨areaIndex (1,3,8),false,(579661/1000000)⟩, ⟨areaIndex (0,5,7),true,(16037/125000)⟩, ⟨areaIndex (4,7,8),true,(10203/100000)⟩,
   ⟨areaIndex (3,7,8),true,(1821/15625)⟩, ⟨areaIndex (3,4,7),true,(327019/1000000)⟩, ⟨areaIndex (1,4,7),true,(35393/250000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 32,[709, 701, 3],⟨areaIndex (0,3,9),true,(165339/500000)⟩⟩, .regular ⟨.polynomial 34,[8, 702, 667],⟨areaIndex (0,5,9),true,(39287/125000)⟩⟩,
   .regular ⟨.polynomial 36,[16, 13, 682],⟨areaIndex (1,2,4),true,(356293/1000000)⟩⟩, .regular ⟨.polynomial 38,[696, 690, 12],⟨areaIndex (1,3,8),true,(18909/62500)⟩⟩,
   .regular ⟨.polynomial 40,[684, 682, 21],⟨areaIndex (2,4,5),true,(161733/500000)⟩⟩, .regular ⟨.polynomial 57,[677, 675, 9],⟨areaIndex (3,4,5),true,(56737/200000)⟩⟩,
   .regular ⟨.polynomial 42,[678, 18, 673],⟨areaIndex (3,4,9),true,(76901/250000)⟩⟩, .regular ⟨.polynomial 2,[7, 694, 700, 12, 13],⟨areaIndex (1,4,7),true,(17699/125000)⟩⟩,
   .regular ⟨.polynomial 3,[29, 1, 8, 690, 26],⟨areaIndex (1,3,9),true,(159157/1000000)⟩⟩, .regular ⟨.polynomial 45,[5, 2, 0, 681, 33],⟨areaIndex (3,8,9),true,(121617/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[45, 4, 716, 10, 35],⟨areaIndex (1,4,5),true,(35107/250000)⟩⟩, .regular ⟨.polynomial 59,[8, 683, 11, 42, 29],⟨areaIndex (1,4,8),true,(180657/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(180657/1000000)⟩, ⟨areaIndex (1,4,5),true,(35107/250000)⟩, ⟨areaIndex (3,8,9),true,(121617/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(159157/1000000)⟩, ⟨areaIndex (1,4,7),true,(17699/125000)⟩, ⟨areaIndex (3,4,9),true,(76901/250000)⟩,
   ⟨areaIndex (3,4,5),true,(56737/200000)⟩, ⟨areaIndex (2,4,5),true,(161733/500000)⟩, ⟨areaIndex (1,3,8),true,(18909/62500)⟩,
   ⟨areaIndex (1,2,4),true,(356293/1000000)⟩, ⟨areaIndex (0,5,9),true,(39287/125000)⟩, ⟨areaIndex (0,3,9),true,(165339/500000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 60,[7, 684, 43, 6, 30],⟨areaIndex (4,5,8),true,(97687/1000000)⟩⟩, .regular ⟨.polynomial 61,[8, 6, 14, 7, 31],⟨areaIndex (4,5,9),true,(229473/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 317, 7, 28, 5, 694, 669],⟨areaIndex (2,3,7),true,(73269/500000)⟩⟩, .regular ⟨.polynomial 48,[4, 724, 721, 708, 729, 25, 17],⟨areaIndex (0,1,4),true,(56549/500000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 6, 288, 688, 17, 686, 39],⟨areaIndex (2,3,8),true,(74539/500000)⟩⟩, .regular ⟨.polynomial 52,[700, 684, 289, 689, 699, 4, 39],⟨areaIndex (2,4,8),true,(126931/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[32, 10, 698],⟨areaIndex (1,2,4),true,(356313/1000000)⟩⟩, .regular ⟨.polynomial 18,[691, 9, 686],⟨areaIndex (3,4,9),true,(307617/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (1,3,4),false,(443451/500000)⟩⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (3,4,9),false,(81333/125000)⟩⟩,
   .regular ⟨.polynomial 25,[17],⟨areaIndex (2,3,4),false,(338267/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[2, 695, 11, 19, 14, 3],⟨areaIndex (3,8,9),true,(15203/125000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(15203/125000)⟩, ⟨areaIndex (2,3,4),false,(338267/500000)⟩, ⟨areaIndex (3,4,9),false,(81333/125000)⟩,
   ⟨areaIndex (1,3,4),false,(443451/500000)⟩, ⟨areaIndex (3,4,9),true,(307617/1000000)⟩, ⟨areaIndex (1,2,4),true,(356313/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(126931/1000000)⟩, ⟨areaIndex (2,3,8),true,(74539/500000)⟩, ⟨areaIndex (0,1,4),true,(56549/500000)⟩,
   ⟨areaIndex (2,3,7),true,(73269/500000)⟩, ⟨areaIndex (4,5,9),true,(229473/1000000)⟩, ⟨areaIndex (4,5,8),true,(97687/1000000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[1, 696, 6, 7, 5, 24],⟨areaIndex (1,4,8),true,(180667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[3, 692, 1, 697, 10, 705, 328],⟨areaIndex (2,7,8),true,(103407/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(103407/1000000)⟩, ⟨areaIndex (1,4,8),true,(180667/1000000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(165339/500000)⟩, ⟨areaIndex (0,5,9),true,(39287/125000)⟩, ⟨areaIndex (1,2,4),true,(356313/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,3,4),true,(17547/25000)⟩, ⟨areaIndex (1,4,8),true,(180667/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(103407/1000000)⟩]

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
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hb56 := replay_sound hs hx hr hb55 steps55_checked
  have hb57 := replay_sound hs hx hr hb56 steps56_checked
  have hsub : exported.all (state56.contains) = true := by decide +kernel
  intro e he
  exact hb57 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmmmmpStage1
