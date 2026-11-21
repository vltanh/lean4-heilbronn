module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmpmpmmp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpmmpStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(300627/500000)), ((21139/200000),(15821/31250)), ((236611/500000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(15821/31250)), ((518609/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((485261/1000000),(907/1000)), ((259507/1000000),(767083/1000000)), ((39739/200000),(156827/250000)), ((16981/62500),(805629/1000000)), ((71/100),(1)), ((119863/1000000),(529251/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,7,9),false,(402639417917/1000000000000)⟩,
   ⟨areaIndex (2,5,9),false,(388615608361/500000000000)⟩, ⟨areaIndex (2,3,9),false,(207323227293/500000000000)⟩, ⟨areaIndex (2,3,5),false,(477995177/500000000)⟩,
   ⟨areaIndex (2,3,4),false,(860124989/1000000000)⟩, ⟨areaIndex (1,5,9),false,(190048836889/200000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,9),false,(205318162191/500000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(435396320721/500000000000)⟩, ⟨areaIndex (0,1,9),false,(118728728583/200000000000)⟩, ⟨areaIndex (0,1,3),false,(11813197483/15625000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(58144003417/200000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,7,9) false false
      [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9])] (402639417917/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (388615608361/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (207323227293/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (477995177/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (860124989/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (190048836889/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (205318162191/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (435396320721/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (118728728583/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (11813197483/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (58144003417/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation2 : Relation := .plucker ⟨1,3,4,5,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 3 0 2 5 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 4 2 3 5 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 4 3 5 8 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 8 2 3 5 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 9 1 3 5 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 4 7 2 3 5 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 4 9 0 1 3 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 5 9 1 3 4 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 7 9 1 2 3 4

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 7 9 2 3 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 8 9 2 3 4 5

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,1,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,2,3,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,3,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,2,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,3,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,4,8,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,5,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (2,3,4,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,5,8,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def terms28 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-1),[(1,2,4),(1,4,7)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,7)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,1,3) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,2,3) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,3,4) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,3,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,4,7) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (0,5,7) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (1,2,4) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,4,7) 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (1,4,9) 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (2,3,8) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (2,5,9) 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (3,4,9) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (3,5,9) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (3,8,9) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 0 3 1 2 4 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 0 3 1 4 5 8

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 0 3 1 4 7 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 1 4 0 3 8 9

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 1 4 3 5 7 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 2 7 0 1 3 5

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (1,3,7,8)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (1,4,7,8)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def terms62 : SignedPoly := [((-1),[(0,1,7),(0,7,9)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,1,9)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation63 : Relation := .six 4 8 0 1 3 5

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 2 8 0 1 3 5

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (0,2,4,8)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (2,3,4) 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 7 9 0 2 3 4

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (0,3,7,9)

def clause68 : Clause := [(relation68.index facts true).getD []]

def terms69 : SignedPoly := [((-1),[(2,5,9),(2,4,5)]), ((20164/15625),[(2,5,9)]), ((-20164/15625),[(2,4,9)])]

def clause69 : Clause := [(terms69.index facts).getD []]

theorem clause69_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause69).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms69 ?_ (by decide +kernel)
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
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms69,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation70 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (0,4,8,9)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (0,5,8,9)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (1,5,8,9)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (3,4,7,9)

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (3,5,7,9)

def clause77 : Clause := [(relation77.index facts false).getD []]

def terms78 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause78 : Clause := [(terms78.index facts).getD []]

theorem clause78_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause78).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms78 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms78,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   clause28_holds S hbox hs,
   clause29_holds S hbox hs,
   clause30_holds S hbox hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   clause62_holds S hs,
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   clause69_holds S hs,
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   clause78_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 49, 46],⟨areaIndex (3,4,8),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 1,[55, 49, 54, 53, 9],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[53, 48, 51, 49, 13],⟨areaIndex (1,5,8),true,(13143/125000)⟩⟩, .regular ⟨.polynomial 3,[69, 53, 68, 55, 23],⟨areaIndex (3,4,7),true,(119687/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 35, 56, 44, 10],⟨areaIndex (1,3,9),true,(53929/500000)⟩⟩, .regular ⟨.polynomial 5,[44, 35, 40, 37, 10],⟨areaIndex (4,5,9),true,(21713/200000)⟩⟩,
   .regular ⟨.polynomial 6,[55, 44, 52, 47, 5],⟨areaIndex (1,2,8),true,(19871/200000)⟩⟩, .regular ⟨.polynomial 7,[75, 57, 44, 80, 65, 5, 17],⟨areaIndex (0,2,7),true,(57929/500000)⟩⟩,
   .regular ⟨.polynomial 8,[38, 62, 43, 60, 48, 55, 13],⟨areaIndex (1,4,9),true,(147123/500000)⟩⟩, .regular ⟨.polynomial 9,[30, 61, 36, 56, 39, 55, 17],⟨areaIndex (3,5,8),true,(134157/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[40, 3, 45, 59, 50, 7, 15],⟨areaIndex (1,8,9),true,(120649/1000000)⟩⟩, .regular ⟨.polynomial 11,[1, 64, 8, 51, 60, 46, 21],⟨areaIndex (2,8,9),true,(101089/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(101089/1000000)⟩, ⟨areaIndex (1,8,9),true,(120649/1000000)⟩, ⟨areaIndex (3,5,8),true,(134157/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(147123/500000)⟩, ⟨areaIndex (0,2,7),true,(57929/500000)⟩, ⟨areaIndex (1,2,8),true,(19871/200000)⟩,
   ⟨areaIndex (4,5,9),true,(21713/200000)⟩, ⟨areaIndex (1,3,9),true,(53929/500000)⟩, ⟨areaIndex (3,4,7),true,(119687/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(13143/125000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (3,4,8),false,(104461/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[55, 35, 47, 8, 52, 38, 12],⟨areaIndex (2,4,7),true,(3273/25000)⟩⟩, .regular ⟨.polynomial 13,[86, 36, 63, 72, 78, 4, 14],⟨areaIndex (0,1,7),true,(1809/15625)⟩⟩,
   .regular ⟨.polynomial 14,[66, 35, 60, 44, 63, 8, 21],⟨areaIndex (3,4,8),true,(63551/500000)⟩⟩, .regular ⟨.polynomial 15,[13, 38, 67, 48, 69, 43, 21],⟨areaIndex (1,7,9),true,(7259/62500)⟩⟩,
   .regular ⟨.polynomial 16,[48, 49, 55, 44, 59, 39, 22],⟨areaIndex (5,7,9),true,(115259/1000000)⟩⟩, .regular ⟨.polynomial 17,[61, 38, 49, 5, 56, 44, 22],⟨areaIndex (4,8,9),true,(74/625)⟩⟩,
   .regular ⟨.polynomial 18,[4, 83, 68],⟨areaIndex (0,1,3),true,(18861/62500)⟩⟩, .regular ⟨.polynomial 19,[11, 84, 61],⟨areaIndex (0,2,3),true,(150929/500000)⟩⟩,
   .regular ⟨.polynomial 20,[84, 80, 5],⟨areaIndex (0,3,4),true,(156551/500000)⟩⟩, .regular ⟨.polynomial 21,[85, 78, 11],⟨areaIndex (0,3,5),true,(320157/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[15, 68, 60],⟨areaIndex (1,2,4),true,(57071/200000)⟩⟩, .regular ⟨.polynomial 23,[34, 73, 19],⟨areaIndex (1,4,7),false,(340809/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(340809/500000)⟩, ⟨areaIndex (1,2,4),true,(57071/200000)⟩, ⟨areaIndex (0,3,5),true,(320157/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(156551/500000)⟩, ⟨areaIndex (0,2,3),true,(150929/500000)⟩, ⟨areaIndex (0,1,3),true,(18861/62500)⟩,
   ⟨areaIndex (4,8,9),true,(74/625)⟩, ⟨areaIndex (5,7,9),true,(115259/1000000)⟩, ⟨areaIndex (1,7,9),true,(7259/62500)⟩,
   ⟨areaIndex (3,4,8),true,(63551/500000)⟩, ⟨areaIndex (0,1,7),true,(1809/15625)⟩, ⟨areaIndex (2,4,7),true,(3273/25000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[70, 13, 6],⟨areaIndex (1,4,9),true,(332049/1000000)⟩⟩, .regular ⟨.polynomial 25,[22, 70, 47],⟨areaIndex (1,5,7),true,(36393/125000)⟩⟩,
   .regular ⟨.polynomial 26,[68, 13, 22],⟨areaIndex (2,3,4),true,(343607/1000000)⟩⟩, .regular ⟨.polynomial 27,[63, 15, 48],⟨areaIndex (2,5,9),true,(287089/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7],⟨areaIndex (0,1,3),false,(343449/500000)⟩⟩, .regular ⟨.polynomial 28,[10],⟨areaIndex (0,3,4),false,(43639/62500)⟩⟩,
   .regular ⟨.polynomial 29,[82],⟨areaIndex (0,1,4),false,(153/500)⟩⟩, .regular ⟨.polynomial 30,[63],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .support 31 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [9, 8] ⟨areaIndex (1,2,7),true,(11903/125000)⟩, .regular ⟨.polynomial 32,[65],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 33,[7],⟨areaIndex (2,4,5),false,(656393/1000000)⟩⟩, .regular ⟨.polynomial 33,[74],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(656393/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,7),true,(11903/125000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (0,1,4),false,(153/500)⟩,
   ⟨areaIndex (0,3,4),false,(43639/62500)⟩, ⟨areaIndex (0,1,3),false,(343449/500000)⟩, ⟨areaIndex (2,5,9),true,(287089/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(343607/1000000)⟩, ⟨areaIndex (1,5,7),true,(36393/125000)⟩, ⟨areaIndex (1,4,9),true,(332049/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[7, 86, 101, 22, 5, 6],⟨areaIndex (0,4,7),false,(550587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[8, 87, 102, 23, 109, 48],⟨areaIndex (1,4,7),false,(637833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[9, 88, 103, 24, 109, 48],⟨areaIndex (1,5,7),false,(709459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[10, 89, 104, 25, 18, 91],⟨areaIndex (3,4,7),true,(4261/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[11, 90, 105, 26, 18, 91],⟨areaIndex (3,5,7),true,(34327/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[59, 83, 106, 33, 103, 80, 73],⟨areaIndex (4,5,7),true,(3527/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[5, 66, 98, 102, 116, 19, 9],⟨areaIndex (1,2,8),true,(62933/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[6, 67, 99, 103, 113, 18, 27],⟨areaIndex (1,8,9),true,(137287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[59, 65, 99, 101, 105, 2, 67],⟨areaIndex (4,7,8),true,(1793/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[58, 83, 91, 2, 59, 9],⟨areaIndex (2,3,8),false,(631343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[56, 5, 20, 96, 99, 86, 18],⟨areaIndex (2,7,9),true,(111229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[57, 37, 44, 96, 100, 87, 19],⟨areaIndex (2,8,9),true,(18461/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(18461/125000)⟩, ⟨areaIndex (2,7,9),true,(111229/1000000)⟩, ⟨areaIndex (2,3,8),false,(631343/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(1793/15625)⟩, ⟨areaIndex (1,8,9),true,(137287/1000000)⟩, ⟨areaIndex (1,2,8),true,(62933/500000)⟩,
   ⟨areaIndex (4,5,7),true,(3527/31250)⟩, ⟨areaIndex (3,5,7),true,(34327/250000)⟩, ⟨areaIndex (3,4,7),true,(4261/31250)⟩,
   ⟨areaIndex (1,5,7),false,(709459/1000000)⟩, ⟨areaIndex (1,4,7),false,(637833/1000000)⟩, ⟨areaIndex (0,4,7),false,(550587/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[10, 3, 93, 94, 119, 110, 106],⟨areaIndex (0,5,8),true,(120119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[10, 71, 94, 46, 101, 81, 9],⟨areaIndex (3,4,8),true,(178207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[16, 9, 87, 92, 124, 31, 121],⟨areaIndex (0,1,7),true,(157221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[5, 80, 85, 93, 90, 83, 76],⟨areaIndex (4,5,7),true,(60199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[17, 77, 88, 90, 5, 75, 35],⟨areaIndex (7,8,9),true,(6171/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[54, 76, 81, 13, 33, 122, 120],⟨areaIndex (0,2,7),true,(145913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[55, 77, 82, 14, 52, 31, 107],⟨areaIndex (1,2,7),true,(119873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[56, 78, 83, 15, 98, 94, 27],⟨areaIndex (2,5,7),true,(336201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[57, 79, 84, 16, 97, 94, 8],⟨areaIndex (2,7,8),true,(128669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[58, 80, 85, 17, 47, 82, 78],⟨areaIndex (5,7,8),true,(19703/200000)⟩⟩,
   .regular ⟨.polynomial 34,[87, 13],⟨areaIndex (1,3,4),true,(357301/500000)⟩⟩, .regular ⟨.polynomial 35,[88, 1],⟨areaIndex (1,3,5),true,(139673/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(139673/200000)⟩, ⟨areaIndex (1,3,4),true,(357301/500000)⟩, ⟨areaIndex (5,7,8),true,(19703/200000)⟩,
   ⟨areaIndex (2,7,8),true,(128669/1000000)⟩, ⟨areaIndex (2,5,7),true,(336201/1000000)⟩, ⟨areaIndex (1,2,7),true,(119873/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(145913/1000000)⟩, ⟨areaIndex (7,8,9),true,(6171/62500)⟩, ⟨areaIndex (4,5,7),true,(60199/500000)⟩,
   ⟨areaIndex (0,1,7),true,(157221/1000000)⟩, ⟨areaIndex (3,4,8),true,(178207/1000000)⟩, ⟨areaIndex (0,5,8),true,(120119/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[89, 2],⟨areaIndex (2,3,5),true,(139673/200000)⟩⟩, .regular ⟨.polynomial 37,[10, 126, 111],⟨areaIndex (0,1,3),true,(343221/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 127, 104],⟨areaIndex (0,2,3),true,(331913/1000000)⟩⟩, .regular ⟨.polynomial 39,[127, 123, 13],⟨areaIndex (0,3,4),true,(364207/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[128, 15, 54],⟨areaIndex (0,3,5),true,(86819/250000)⟩⟩, .regular ⟨.polynomial 41,[125, 121, 20],⟨areaIndex (0,4,7),true,(18797/62500)⟩⟩,
   .regular ⟨.polynomial 42,[17, 122, 8],⟨areaIndex (0,5,7),true,(155817/500000)⟩⟩, .regular ⟨.polynomial 43,[24, 113, 105],⟨areaIndex (1,2,4),true,(155933/500000)⟩⟩,
   .regular ⟨.polynomial 44,[114, 113, 23],⟨areaIndex (1,4,7),true,(18797/62500)⟩⟩, .regular ⟨.polynomial 45,[115, 25, 51],⟨areaIndex (1,4,9),true,(348687/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[112, 13, 99],⟨areaIndex (2,3,8),true,(314669/1000000)⟩⟩, .regular ⟨.polynomial 47,[107, 23, 92],⟨areaIndex (2,5,9),true,(41711/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(41711/125000)⟩, ⟨areaIndex (2,3,8),true,(314669/1000000)⟩, ⟨areaIndex (1,4,9),true,(348687/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(18797/62500)⟩, ⟨areaIndex (1,2,4),true,(155933/500000)⟩, ⟨areaIndex (0,5,7),true,(155817/500000)⟩,
   ⟨areaIndex (0,4,7),true,(18797/62500)⟩, ⟨areaIndex (0,3,5),true,(86819/250000)⟩, ⟨areaIndex (0,3,4),true,(364207/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(331913/1000000)⟩, ⟨areaIndex (0,1,3),true,(343221/1000000)⟩, ⟨areaIndex (2,3,5),true,(139673/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 48,[32, 100, 95],⟨areaIndex (3,4,9),true,(20147/62500)⟩⟩, .regular ⟨.polynomial 49,[32, 101, 56],⟨areaIndex (3,5,9),true,(345567/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[103, 102, 21],⟨areaIndex (3,8,9),true,(4449/15625)⟩⟩, .regular ⟨.polynomial 1,[7, 70, 128, 16, 83],⟨areaIndex (1,2,3),true,(4477/40000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 126, 141, 16, 47],⟨areaIndex (3,5,7),true,(14157/100000)⟩⟩, .regular ⟨.polynomial 4,[1, 4, 18, 117, 41],⟨areaIndex (1,3,9),true,(28443/200000)⟩⟩,
   .regular ⟨.polynomial 52,[150, 110, 140, 19, 48],⟨areaIndex (1,4,5),true,(109259/1000000)⟩⟩, .regular ⟨.polynomial 53,[11, 143, 117, 17, 125, 16, 49],⟨areaIndex (1,2,8),true,(131463/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[1, 144, 105, 18, 126, 15, 50],⟨areaIndex (1,5,8),true,(106523/1000000)⟩⟩, .regular ⟨.polynomial 55,[12, 145, 36, 19, 127, 146, 51],⟨areaIndex (1,7,8),true,(108853/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[146, 12, 7, 154, 145, 128, 93],⟨areaIndex (0,8,9),true,(49463/500000)⟩⟩, .regular ⟨.polynomial 57,[6, 129, 25, 24, 112, 4, 45],⟨areaIndex (3,5,8),true,(2296/15625)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(2296/15625)⟩, ⟨areaIndex (0,8,9),true,(49463/500000)⟩, ⟨areaIndex (1,7,8),true,(108853/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(106523/1000000)⟩, ⟨areaIndex (1,2,8),true,(131463/1000000)⟩, ⟨areaIndex (1,4,5),true,(109259/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(28443/200000)⟩, ⟨areaIndex (3,5,7),true,(14157/100000)⟩, ⟨areaIndex (1,2,3),true,(4477/40000)⟩,
   ⟨areaIndex (3,8,9),true,(4449/15625)⟩, ⟨areaIndex (3,5,9),true,(345567/1000000)⟩, ⟨areaIndex (3,4,9),true,(20147/62500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 10,[10, 4, 12, 133, 124, 3, 50],⟨areaIndex (1,8,9),true,(81827/500000)⟩⟩, .regular ⟨.polynomial 58,[23, 29, 20, 30, 156, 127, 95],⟨areaIndex (0,2,7),true,(167313/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[118, 39, 125, 114, 25, 109, 50],⟨areaIndex (5,7,9),true,(28083/200000)⟩⟩, .regular ⟨.polynomial 19,[1, 152, 129],⟨areaIndex (0,2,3),true,(353313/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[152, 39, 4],⟨areaIndex (0,3,5),true,(360063/1000000)⟩⟩, .regular ⟨.polynomial 22,[9, 135, 127],⟨areaIndex (1,2,4),true,(317463/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[140, 8, 119],⟨areaIndex (1,3,8),true,(294853/1000000)⟩⟩, .regular ⟨.polynomial 60,[137, 9, 46],⟨areaIndex (1,4,7),true,(63321/200000)⟩⟩,
   .regular ⟨.polynomial 25,[11, 10, 34],⟨areaIndex (1,5,7),true,(313891/1000000)⟩⟩, .regular ⟨.polynomial 28,[29],⟨areaIndex (0,1,3),false,(635793/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[32],⟨areaIndex (0,3,4),false,(656779/1000000)⟩⟩, .regular ⟨.polynomial 29,[36],⟨areaIndex (0,1,4),false,(142699/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(142699/500000)⟩, ⟨areaIndex (0,3,4),false,(656779/1000000)⟩, ⟨areaIndex (0,1,3),false,(635793/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(313891/1000000)⟩, ⟨areaIndex (1,4,7),true,(63321/200000)⟩, ⟨areaIndex (1,3,8),true,(294853/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(317463/1000000)⟩, ⟨areaIndex (0,3,5),true,(360063/1000000)⟩, ⟨areaIndex (0,2,3),true,(353313/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(28083/200000)⟩, ⟨areaIndex (0,2,7),true,(167313/1000000)⟩, ⟨areaIndex (1,8,9),true,(81827/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[2, 146, 161, 45, 0, 1],⟨areaIndex (0,4,7),false,(253193/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[3, 147, 162, 46, 169, 108],⟨areaIndex (1,4,7),false,(308609/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[4, 148, 163, 47, 169, 108],⟨areaIndex (1,5,7),false,(137379/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[5, 149, 164, 48, 35, 40],⟨areaIndex (3,4,7),true,(157801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 150, 165, 49, 11, 40],⟨areaIndex (3,5,7),true,(7741/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[4, 56, 157, 161, 175, 11, 46],⟨areaIndex (1,2,8),true,(69579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[117, 123, 19, 53, 36, 50, 125],⟨areaIndex (4,7,8),true,(118031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[114, 53, 149, 12, 43, 24],⟨areaIndex (1,5,8),true,(54323/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[114, 3, 11, 154, 157, 144, 32],⟨areaIndex (2,7,9),true,(57803/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[115, 21, 1, 14, 158, 145, 33],⟨areaIndex (2,8,9),true,(2573/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[8, 3, 24, 152, 177, 168, 39],⟨areaIndex (0,5,8),true,(62971/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[8, 49, 25, 3, 48, 139, 7],⟨areaIndex (3,4,8),true,(481/2500)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(481/2500)⟩, ⟨areaIndex (0,5,8),true,(62971/500000)⟩, ⟨areaIndex (2,8,9),true,(2573/15625)⟩,
   ⟨areaIndex (2,7,9),true,(57803/500000)⟩, ⟨areaIndex (1,5,8),true,(54323/500000)⟩, ⟨areaIndex (4,7,8),true,(118031/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(69579/500000)⟩, ⟨areaIndex (3,5,7),true,(7741/50000)⟩, ⟨areaIndex (3,4,7),true,(157801/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(137379/200000)⟩, ⟨areaIndex (1,4,7),false,(308609/500000)⟩, ⟨areaIndex (0,4,7),false,(253193/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[115, 129, 23, 4, 16, 56, 131],⟨areaIndex (4,7,8),true,(59801/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[75, 8, 53, 151, 183, 47, 180],⟨areaIndex (0,1,7),true,(743/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[111, 133, 138, 10, 34, 20, 163],⟨areaIndex (1,2,7),true,(25123/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[112, 134, 139, 11, 50, 150, 39],⟨areaIndex (2,5,7),true,(21727/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[113, 135, 140, 12, 41, 150, 6],⟨areaIndex (2,7,8),true,(139001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[114, 136, 141, 13, 29, 138, 134],⟨areaIndex (5,7,8),true,(25057/250000)⟩⟩,
   .regular ⟨.polynomial 34,[143, 5],⟨areaIndex (1,3,4),true,(179863/250000)⟩⟩, .regular ⟨.polynomial 35,[144, 1],⟨areaIndex (1,3,5),true,(350039/500000)⟩⟩,
   .regular ⟨.polynomial 36,[145, 2],⟨areaIndex (2,3,5),true,(350039/500000)⟩⟩, .regular ⟨.polynomial 37,[7, 182, 167],⟨areaIndex (0,1,3),true,(1487/4000)⟩⟩,
   .regular ⟨.polynomial 39,[182, 178, 10],⟨areaIndex (0,3,4),true,(473/1250)⟩⟩, .regular ⟨.polynomial 40,[183, 12, 35],⟨areaIndex (0,3,5),true,(182943/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(182943/500000)⟩, ⟨areaIndex (0,3,4),true,(473/1250)⟩, ⟨areaIndex (0,1,3),true,(1487/4000)⟩,
   ⟨areaIndex (2,3,5),true,(350039/500000)⟩, ⟨areaIndex (1,3,5),true,(350039/500000)⟩, ⟨areaIndex (1,3,4),true,(179863/250000)⟩,
   ⟨areaIndex (5,7,8),true,(25057/250000)⟩, ⟨areaIndex (2,7,8),true,(139001/1000000)⟩, ⟨areaIndex (2,5,7),true,(21727/62500)⟩,
   ⟨areaIndex (1,2,7),true,(25123/200000)⟩, ⟨areaIndex (0,1,7),true,(743/4000)⟩, ⟨areaIndex (4,7,8),true,(59801/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 42,[13, 176, 6],⟨areaIndex (0,5,7),true,(31917/100000)⟩⟩, .regular ⟨.polynomial 43,[19, 167, 159],⟨areaIndex (1,2,4),true,(162579/500000)⟩⟩,
   .regular ⟨.polynomial 44,[168, 40, 13],⟨areaIndex (1,4,7),true,(64291/200000)⟩⟩, .regular ⟨.polynomial 46,[165, 10, 152],⟨areaIndex (2,3,8),true,(325001/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[160, 18, 145],⟨areaIndex (2,5,9),true,(21917/62500)⟩⟩, .regular ⟨.polynomial 48,[25, 153, 148],⟨areaIndex (3,4,9),true,(343801/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[25, 154, 39],⟨areaIndex (3,5,9),true,(77647/200000)⟩⟩, .regular ⟨.polynomial 61,[9, 48, 198, 12, 137],⟨areaIndex (0,1,4),true,(108593/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[6, 50, 181, 13, 136],⟨areaIndex (1,2,3),true,(31631/250000)⟩⟩, .regular ⟨.polynomial 51,[9, 179, 194, 13, 35],⟨areaIndex (3,5,7),true,(77961/500000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 4, 15, 170, 94],⟨areaIndex (1,3,9),true,(153131/1000000)⟩⟩, .regular ⟨.polynomial 52,[3, 163, 193, 16, 36],⟨areaIndex (1,4,5),true,(117251/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(117251/1000000)⟩, ⟨areaIndex (1,3,9),true,(153131/1000000)⟩, ⟨areaIndex (3,5,7),true,(77961/500000)⟩,
   ⟨areaIndex (1,2,3),true,(31631/250000)⟩, ⟨areaIndex (0,1,4),true,(108593/1000000)⟩, ⟨areaIndex (3,5,9),true,(77647/200000)⟩,
   ⟨areaIndex (3,4,9),true,(343801/1000000)⟩, ⟨areaIndex (2,5,9),true,(21917/62500)⟩, ⟨areaIndex (2,3,8),true,(325001/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(64291/200000)⟩, ⟨areaIndex (1,2,4),true,(162579/500000)⟩, ⟨areaIndex (0,5,7),true,(31917/100000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 53,[10, 196, 170, 14, 178, 44, 37],⟨areaIndex (1,2,8),true,(148711/1000000)⟩⟩, .regular ⟨.polynomial 54,[1, 197, 158, 15, 179, 13, 38],⟨areaIndex (1,5,8),true,(30263/250000)⟩⟩,
   .regular ⟨.polynomial 55,[11, 198, 25, 16, 180, 199, 39],⟨areaIndex (1,7,8),true,(7899/62500)⟩⟩, .regular ⟨.polynomial 57,[5, 181, 21, 20, 164, 3, 37],⟨areaIndex (3,5,8),true,(15799/100000)⟩⟩,
   .regular ⟨.polynomial 10,[9, 3, 11, 45, 176, 2, 102],⟨areaIndex (1,8,9),true,(38013/200000)⟩⟩, .regular ⟨.polynomial 58,[19, 25, 17, 26, 208, 179, 147],⟨areaIndex (0,2,7),true,(185667/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[170, 33, 177, 166, 21, 161, 102],⟨areaIndex (5,7,9),true,(353/2500)⟩⟩, .regular ⟨.polynomial 19,[1, 204, 181],⟨areaIndex (0,2,3),true,(371667/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[204, 33, 4],⟨areaIndex (0,3,5),true,(94233/250000)⟩⟩, .regular ⟨.polynomial 22,[8, 187, 179],⟨areaIndex (1,2,4),true,(334711/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[192, 7, 171],⟨areaIndex (1,3,8),true,(4881/15625)⟩⟩, .regular ⟨.polynomial 60,[189, 8, 34],⟨areaIndex (1,4,7),true,(169493/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(169493/500000)⟩, ⟨areaIndex (1,3,8),true,(4881/15625)⟩, ⟨areaIndex (1,2,4),true,(334711/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(94233/250000)⟩, ⟨areaIndex (0,2,3),true,(371667/1000000)⟩, ⟨areaIndex (5,7,9),true,(353/2500)⟩,
   ⟨areaIndex (0,2,7),true,(185667/1000000)⟩, ⟨areaIndex (1,8,9),true,(38013/200000)⟩, ⟨areaIndex (3,5,8),true,(15799/100000)⟩,
   ⟨areaIndex (1,7,8),true,(7899/62500)⟩, ⟨areaIndex (1,5,8),true,(30263/250000)⟩, ⟨areaIndex (1,2,8),true,(148711/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 25,[10, 9, 30],⟨areaIndex (1,5,7),true,(21729/62500)⟩⟩, .regular ⟨.polynomial 28,[26],⟨areaIndex (0,1,3),false,(777/1250)⟩⟩,
   .regular ⟨.polynomial 28,[28],⟨areaIndex (0,3,4),false,(2513/4000)⟩⟩, .regular ⟨.polynomial 29,[19],⟨areaIndex (1,3,4),false,(891407/1000000)⟩⟩,
   .support 31 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [6, 50] ⟨areaIndex (1,2,7),true,(66383/500000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[3, 199, 214, 39, 219, 166],⟨areaIndex (0,7,9),false,(53769/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[4, 200, 215, 40, 22, 2],⟨areaIndex (1,4,7),false,(608427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[5, 201, 216, 41, 222, 161],⟨areaIndex (1,5,7),false,(67997/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[6, 202, 217, 42, 33, 37],⟨areaIndex (3,4,7),true,(164253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[7, 203, 218, 43, 12, 37],⟨areaIndex (3,5,7),true,(32227/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[164, 0, 9, 204, 207, 194, 29],⟨areaIndex (2,7,9),true,(117201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[165, 19, 21, 12, 208, 195, 30],⟨areaIndex (2,8,9),true,(174291/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(174291/1000000)⟩, ⟨areaIndex (2,7,9),true,(117201/1000000)⟩, ⟨areaIndex (3,5,7),true,(32227/200000)⟩,
   ⟨areaIndex (3,4,7),true,(164253/1000000)⟩, ⟨areaIndex (1,5,7),false,(67997/100000)⟩, ⟨areaIndex (1,4,7),false,(608427/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(53769/100000)⟩, ⟨areaIndex (1,2,7),true,(66383/500000)⟩, ⟨areaIndex (1,3,4),false,(891407/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(2513/4000)⟩, ⟨areaIndex (0,1,3),false,(777/1250)⟩, ⟨areaIndex (1,5,7),true,(21729/62500)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[5, 47, 21, 202, 227, 218, 35],⟨areaIndex (0,5,8),true,(12757/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[5, 43, 22, 23, 42, 189, 4],⟨areaIndex (3,4,8),true,(24753/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[165, 179, 21, 24, 14, 106, 181],⟨areaIndex (4,7,8),true,(61277/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[125, 5, 47, 201, 233, 41, 230],⟨areaIndex (0,1,7),true,(99919/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[161, 183, 188, 7, 43, 199, 35],⟨areaIndex (2,5,7),true,(352389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[162, 184, 189, 8, 37, 199, 5],⟨areaIndex (2,7,8),true,(143329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[163, 185, 190, 9, 26, 187, 183],⟨areaIndex (5,7,8),true,(101709/1000000)⟩⟩, .regular ⟨.polynomial 34,[192, 4],⟨areaIndex (1,3,4),true,(180601/250000)⟩⟩,
   .regular ⟨.polynomial 35,[193, 1],⟨areaIndex (1,3,5),true,(701559/1000000)⟩⟩, .regular ⟨.polynomial 36,[194, 2],⟨areaIndex (2,3,5),true,(701559/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 231, 216],⟨areaIndex (0,1,3),true,(192919/500000)⟩⟩, .regular ⟨.polynomial 39,[231, 227, 9],⟨areaIndex (0,3,4),true,(48003/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(48003/125000)⟩, ⟨areaIndex (0,1,3),true,(192919/500000)⟩, ⟨areaIndex (2,3,5),true,(701559/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(701559/1000000)⟩, ⟨areaIndex (1,3,4),true,(180601/250000)⟩, ⟨areaIndex (5,7,8),true,(101709/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(143329/1000000)⟩, ⟨areaIndex (2,5,7),true,(352389/1000000)⟩, ⟨areaIndex (0,1,7),true,(99919/500000)⟩,
   ⟨areaIndex (4,7,8),true,(61277/500000)⟩, ⟨areaIndex (3,4,8),true,(24753/125000)⟩, ⟨areaIndex (0,5,8),true,(12757/100000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 40,[232, 11, 32],⟨areaIndex (0,3,5),true,(1183/3125)⟩⟩, .regular ⟨.polynomial 42,[12, 225, 6],⟨areaIndex (0,5,7),true,(322279/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[216, 35, 11],⟨areaIndex (1,4,7),true,(170969/500000)⟩⟩, .regular ⟨.polynomial 46,[213, 9, 200],⟨areaIndex (2,3,8),true,(329329/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[208, 16, 193],⟨areaIndex (2,5,9),true,(360291/1000000)⟩⟩, .regular ⟨.polynomial 48,[20, 201, 196],⟨areaIndex (3,4,9),true,(350253/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[20, 202, 35],⟨areaIndex (3,5,9),true,(79067/200000)⟩⟩, .regular ⟨.polynomial 61,[8, 43, 246, 11, 185],⟨areaIndex (0,1,4),true,(113539/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[34, 45, 229, 12, 184],⟨areaIndex (1,2,3),true,(33109/250000)⟩⟩, .regular ⟨.polynomial 51,[8, 227, 242, 12, 31],⟨areaIndex (3,5,7),true,(101/625)⟩⟩,
   .regular ⟨.polynomial 4,[1, 4, 14, 218, 142],⟨areaIndex (1,3,9),true,(39379/250000)⟩⟩, .regular ⟨.polynomial 52,[3, 211, 241, 15, 32],⟨areaIndex (1,4,5),true,(3867/31250)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(3867/31250)⟩, ⟨areaIndex (1,3,9),true,(39379/250000)⟩, ⟨areaIndex (3,5,7),true,(101/625)⟩,
   ⟨areaIndex (1,2,3),true,(33109/250000)⟩, ⟨areaIndex (0,1,4),true,(113539/1000000)⟩, ⟨areaIndex (3,5,9),true,(79067/200000)⟩,
   ⟨areaIndex (3,4,9),true,(350253/1000000)⟩, ⟨areaIndex (2,5,9),true,(360291/1000000)⟩, ⟨areaIndex (2,3,8),true,(329329/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(170969/500000)⟩, ⟨areaIndex (0,5,7),true,(322279/1000000)⟩, ⟨areaIndex (0,3,5),true,(1183/3125)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 53,[38, 244, 218, 13, 226, 40, 33],⟨areaIndex (1,2,8),true,(2021/12500)⟩⟩, .regular ⟨.polynomial 54,[1, 245, 206, 14, 227, 12, 34],⟨areaIndex (1,5,8),true,(131471/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[11, 246, 23, 15, 228, 247, 35],⟨areaIndex (1,7,8),true,(2793/20000)⟩⟩, .regular ⟨.polynomial 57,[5, 229, 20, 19, 212, 3, 32],⟨areaIndex (3,5,8),true,(164377/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[9, 3, 11, 41, 224, 2, 150],⟨areaIndex (1,8,9),true,(208041/1000000)⟩⟩, .regular ⟨.polynomial 58,[18, 24, 16, 36, 256, 227, 195],⟨areaIndex (0,2,7),true,(24601/125000)⟩⟩,
   .regular ⟨.polynomial 16,[218, 31, 225, 214, 20, 209, 150],⟨areaIndex (5,7,9),true,(141597/1000000)⟩⟩, .regular ⟨.polynomial 19,[1, 252, 229],⟨areaIndex (0,2,3),true,(47851/125000)⟩⟩,
   .regular ⟨.polynomial 21,[252, 31, 4],⟨areaIndex (0,3,5),true,(384947/1000000)⟩⟩, .regular ⟨.polynomial 22,[8, 235, 227],⟨areaIndex (1,2,4),true,(2173/6250)⟩⟩,
   .regular ⟨.polynomial 59,[240, 7, 219],⟨areaIndex (1,3,8),true,(6513/20000)⟩⟩, .regular ⟨.polynomial 60,[237, 8, 32],⟨areaIndex (1,4,7),true,(88801/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(88801/250000)⟩, ⟨areaIndex (1,3,8),true,(6513/20000)⟩, ⟨areaIndex (1,2,4),true,(2173/6250)⟩,
   ⟨areaIndex (0,3,5),true,(384947/1000000)⟩, ⟨areaIndex (0,2,3),true,(47851/125000)⟩, ⟨areaIndex (5,7,9),true,(141597/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(24601/125000)⟩, ⟨areaIndex (1,8,9),true,(208041/1000000)⟩, ⟨areaIndex (3,5,8),true,(164377/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(2793/20000)⟩, ⟨areaIndex (1,5,8),true,(131471/1000000)⟩, ⟨areaIndex (1,2,8),true,(2021/12500)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 25,[10, 9, 29],⟨areaIndex (1,5,7),true,(37283/100000)⟩⟩, .regular ⟨.polynomial 28,[25],⟨areaIndex (0,1,3),false,(76997/125000)⟩⟩,
   .regular ⟨.polynomial 28,[27],⟨areaIndex (0,3,4),false,(307081/500000)⟩⟩, .regular ⟨.polynomial 29,[19],⟨areaIndex (1,3,4),false,(886461/1000000)⟩⟩,
   .support 62 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [36, 46] ⟨areaIndex (0,1,9),true,(47401/500000)⟩, .support 31 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [7, 46] ⟨areaIndex (1,2,7),true,(70449/500000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[4, 248, 263, 38, 1, 215],⟨areaIndex (0,7,9),false,(535141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[5, 249, 264, 39, 23, 3],⟨areaIndex (1,4,7),false,(150411/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[6, 250, 265, 40, 271, 210],⟨areaIndex (1,5,7),false,(338569/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[7, 251, 266, 41, 33, 37],⟨areaIndex (3,4,7),true,(20881/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[8, 252, 267, 42, 13, 37],⟨areaIndex (3,5,7),true,(4101/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[213, 0, 10, 253, 256, 243, 30],⟨areaIndex (2,7,9),true,(14763/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(14763/125000)⟩, ⟨areaIndex (3,5,7),true,(4101/25000)⟩, ⟨areaIndex (3,4,7),true,(20881/125000)⟩,
   ⟨areaIndex (1,5,7),false,(338569/500000)⟩, ⟨areaIndex (1,4,7),false,(150411/250000)⟩, ⟨areaIndex (0,7,9),false,(535141/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(70449/500000)⟩, ⟨areaIndex (0,1,9),true,(47401/500000)⟩, ⟨areaIndex (1,3,4),false,(886461/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(307081/500000)⟩, ⟨areaIndex (0,1,3),false,(76997/125000)⟩, ⟨areaIndex (1,5,7),true,(37283/100000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[214, 20, 22, 13, 257, 244, 31],⟨areaIndex (2,8,9),true,(180907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[5, 46, 22, 251, 276, 267, 35],⟨areaIndex (0,5,8),true,(128441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[5, 43, 23, 24, 42, 238, 4],⟨areaIndex (3,4,8),true,(50479/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[214, 228, 22, 25, 15, 155, 230],⟨areaIndex (4,7,8),true,(6233/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[174, 5, 47, 250, 282, 41, 279],⟨areaIndex (0,1,7),true,(206773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[210, 232, 237, 7, 43, 248, 36],⟨areaIndex (2,5,7),true,(44399/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[211, 233, 238, 8, 38, 248, 5],⟨areaIndex (2,7,8),true,(36457/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[212, 234, 239, 9, 27, 236, 232],⟨areaIndex (5,7,8),true,(25641/250000)⟩⟩,
   .regular ⟨.polynomial 34,[241, 4],⟨areaIndex (1,3,4),true,(72451/100000)⟩⟩, .regular ⟨.polynomial 35,[242, 1],⟨areaIndex (1,3,5),true,(351207/500000)⟩⟩,
   .regular ⟨.polynomial 36,[243, 2],⟨areaIndex (2,3,5),true,(351207/500000)⟩⟩, .regular ⟨.polynomial 37,[6, 280, 265],⟨areaIndex (0,1,3),true,(392773/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(392773/1000000)⟩, ⟨areaIndex (2,3,5),true,(351207/500000)⟩, ⟨areaIndex (1,3,5),true,(351207/500000)⟩,
   ⟨areaIndex (1,3,4),true,(72451/100000)⟩, ⟨areaIndex (5,7,8),true,(25641/250000)⟩, ⟨areaIndex (2,7,8),true,(36457/250000)⟩,
   ⟨areaIndex (2,5,7),true,(44399/125000)⟩, ⟨areaIndex (0,1,7),true,(206773/1000000)⟩, ⟨areaIndex (4,7,8),true,(6233/50000)⟩,
   ⟨areaIndex (3,4,8),true,(50479/250000)⟩, ⟨areaIndex (0,5,8),true,(128441/1000000)⟩, ⟨areaIndex (2,8,9),true,(180907/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 39,[280, 276, 9],⟨areaIndex (0,3,4),true,(96979/250000)⟩⟩, .regular ⟨.polynomial 40,[281, 11, 33],⟨areaIndex (0,3,5),true,(192909/500000)⟩⟩,
   .regular ⟨.polynomial 42,[12, 274, 6],⟨areaIndex (0,5,7),true,(64801/200000)⟩⟩, .regular ⟨.polynomial 44,[265, 36, 11],⟨areaIndex (1,4,7),true,(35731/100000)⟩⟩,
   .regular ⟨.polynomial 46,[262, 9, 249],⟨areaIndex (2,3,8),true,(82957/250000)⟩⟩, .regular ⟨.polynomial 47,[257, 16, 242],⟨areaIndex (2,5,9),true,(366907/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[20, 250, 245],⟨areaIndex (3,4,9),true,(44131/125000)⟩⟩, .regular ⟨.polynomial 49,[20, 251, 36],⟨areaIndex (3,5,9),true,(398637/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[8, 44, 295, 11, 234],⟨areaIndex (0,1,4),true,(58567/500000)⟩⟩, .regular ⟨.polynomial 1,[35, 46, 278, 12, 233],⟨areaIndex (1,2,3),true,(6829/50000)⟩⟩,
   .regular ⟨.polynomial 51,[8, 276, 291, 12, 32],⟨areaIndex (3,5,7),true,(164301/1000000)⟩⟩, .regular ⟨.polynomial 4,[1, 4, 14, 267, 191],⟨areaIndex (1,3,9),true,(160331/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(160331/1000000)⟩, ⟨areaIndex (3,5,7),true,(164301/1000000)⟩, ⟨areaIndex (1,2,3),true,(6829/50000)⟩,
   ⟨areaIndex (0,1,4),true,(58567/500000)⟩, ⟨areaIndex (3,5,9),true,(398637/1000000)⟩, ⟨areaIndex (3,4,9),true,(44131/125000)⟩,
   ⟨areaIndex (2,5,9),true,(366907/1000000)⟩, ⟨areaIndex (2,3,8),true,(82957/250000)⟩, ⟨areaIndex (1,4,7),true,(35731/100000)⟩,
   ⟨areaIndex (0,5,7),true,(64801/200000)⟩, ⟨areaIndex (0,3,5),true,(192909/500000)⟩, ⟨areaIndex (0,3,4),true,(96979/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 52,[3, 260, 290, 15, 33],⟨areaIndex (1,4,5),true,(63723/500000)⟩⟩, .regular ⟨.polynomial 53,[39, 293, 267, 13, 275, 41, 34],⟨areaIndex (1,2,8),true,(17009/100000)⟩⟩,
   .regular ⟨.polynomial 54,[1, 294, 255, 14, 276, 12, 35],⟨areaIndex (1,5,8),true,(137197/1000000)⟩⟩, .regular ⟨.polynomial 55,[11, 295, 23, 15, 277, 296, 36],⟨areaIndex (1,7,8),true,(147911/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[5, 278, 20, 19, 261, 3, 32],⟨areaIndex (3,5,8),true,(84303/500000)⟩⟩, .regular ⟨.polynomial 10,[9, 3, 11, 42, 273, 2, 199],⟨areaIndex (1,8,9),true,(110279/500000)⟩⟩,
   .regular ⟨.polynomial 58,[18, 24, 16, 36, 305, 276, 244],⟨areaIndex (0,2,7),true,(20453/100000)⟩⟩, .regular ⟨.polynomial 16,[267, 31, 274, 263, 20, 258, 199],⟨areaIndex (5,7,9),true,(2216/15625)⟩⟩,
   .regular ⟨.polynomial 19,[1, 301, 278],⟨areaIndex (0,2,3),true,(39053/100000)⟩⟩, .regular ⟨.polynomial 21,[301, 31, 4],⟨areaIndex (0,3,5),true,(390047/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 284, 276],⟨areaIndex (1,2,4),true,(35609/100000)⟩⟩, .regular ⟨.polynomial 59,[289, 7, 268],⟨areaIndex (1,3,8),true,(333911/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(333911/1000000)⟩, ⟨areaIndex (1,2,4),true,(35609/100000)⟩, ⟨areaIndex (0,3,5),true,(390047/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(39053/100000)⟩, ⟨areaIndex (5,7,9),true,(2216/15625)⟩, ⟨areaIndex (0,2,7),true,(20453/100000)⟩,
   ⟨areaIndex (1,8,9),true,(110279/500000)⟩, ⟨areaIndex (3,5,8),true,(84303/500000)⟩, ⟨areaIndex (1,7,8),true,(147911/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(137197/1000000)⟩, ⟨areaIndex (1,2,8),true,(17009/100000)⟩, ⟨areaIndex (1,4,5),true,(63723/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 60,[286, 8, 32],⟨areaIndex (1,4,7),true,(365571/1000000)⟩⟩, .regular ⟨.polynomial 25,[10, 9, 29],⟨areaIndex (1,5,7),true,(48459/125000)⟩⟩,
   .regular ⟨.polynomial 28,[25],⟨areaIndex (0,1,3),false,(153021/250000)⟩⟩, .regular ⟨.polynomial 28,[27],⟨areaIndex (0,3,4),false,(607227/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[19],⟨areaIndex (1,3,4),false,(441433/500000)⟩⟩, .support 62 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [36, 46] ⟨areaIndex (0,1,9),true,(6163/62500)⟩,
   .support 31 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [7, 46] ⟨areaIndex (1,2,7),true,(146667/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[4, 297, 312, 38, 1, 264],⟨areaIndex (0,7,9),false,(3331/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[5, 298, 313, 39, 23, 3],⟨areaIndex (1,4,7),false,(37299/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[6, 299, 314, 40, 320, 259],⟨areaIndex (1,5,7),false,(168787/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[7, 300, 315, 41, 33, 37],⟨areaIndex (3,4,7),true,(169021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[8, 301, 316, 42, 13, 37],⟨areaIndex (3,5,7),true,(41497/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(41497/250000)⟩, ⟨areaIndex (3,4,7),true,(169021/1000000)⟩, ⟨areaIndex (1,5,7),false,(168787/250000)⟩,
   ⟨areaIndex (1,4,7),false,(37299/62500)⟩, ⟨areaIndex (0,7,9),false,(3331/6250)⟩, ⟨areaIndex (1,2,7),true,(146667/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(6163/62500)⟩, ⟨areaIndex (1,3,4),false,(441433/500000)⟩, ⟨areaIndex (0,3,4),false,(607227/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(153021/250000)⟩, ⟨areaIndex (1,5,7),true,(48459/125000)⟩, ⟨areaIndex (1,4,7),true,(365571/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[262, 0, 10, 302, 305, 292, 30],⟨areaIndex (2,7,9),true,(59363/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[263, 20, 22, 13, 306, 293, 31],⟨areaIndex (2,8,9),true,(23171/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[5, 46, 22, 300, 325, 316, 35],⟨areaIndex (0,5,8),true,(64499/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[5, 43, 23, 24, 42, 287, 4],⟨areaIndex (3,4,8),true,(204383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[263, 277, 22, 25, 15, 204, 279],⟨areaIndex (4,7,8),true,(25207/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[223, 5, 47, 299, 331, 41, 328],⟨areaIndex (0,1,7),true,(105197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[259, 281, 286, 7, 43, 297, 36],⟨areaIndex (2,5,7),true,(357149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[260, 282, 287, 8, 38, 297, 5],⟨areaIndex (2,7,8),true,(59/400)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[261, 283, 288, 9, 27, 285, 281],⟨areaIndex (5,7,8),true,(103131/1000000)⟩⟩, .regular ⟨.polynomial 34,[290, 4],⟨areaIndex (1,3,4),true,(145177/200000)⟩⟩,
   .regular ⟨.polynomial 35,[291, 1],⟨areaIndex (1,3,5),true,(702981/1000000)⟩⟩, .regular ⟨.polynomial 36,[292, 2],⟨areaIndex (2,3,5),true,(702981/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(702981/1000000)⟩, ⟨areaIndex (1,3,5),true,(702981/1000000)⟩, ⟨areaIndex (1,3,4),true,(145177/200000)⟩,
   ⟨areaIndex (5,7,8),true,(103131/1000000)⟩, ⟨areaIndex (2,7,8),true,(59/400)⟩, ⟨areaIndex (2,5,7),true,(357149/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(105197/500000)⟩, ⟨areaIndex (4,7,8),true,(25207/200000)⟩, ⟨areaIndex (3,4,8),true,(204383/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(64499/500000)⟩, ⟨areaIndex (2,8,9),true,(23171/125000)⟩, ⟨areaIndex (2,7,9),true,(59363/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 37,[6, 329, 314],⟨areaIndex (0,1,3),true,(198197/500000)⟩⟩, .regular ⟨.polynomial 40,[329, 10, 32],⟨areaIndex (0,3,5),true,(97651/250000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 322, 5],⟨areaIndex (0,5,7),true,(325129/1000000)⟩⟩, .regular ⟨.polynomial 44,[313, 35, 10],⟨areaIndex (1,4,7),true,(183473/500000)⟩⟩,
   .regular ⟨.polynomial 46,[310, 8, 297],⟨areaIndex (2,3,8),true,(667/2000)⟩⟩, .regular ⟨.polynomial 47,[305, 15, 290],⟨areaIndex (2,5,9),true,(46421/125000)⟩⟩,
   .regular ⟨.polynomial 48,[19, 298, 293],⟨areaIndex (3,4,9),true,(355021/1000000)⟩⟩, .regular ⟨.polynomial 49,[19, 299, 35],⟨areaIndex (3,5,9),true,(100203/250000)⟩⟩,
   .regular ⟨.polynomial 61,[7, 43, 343, 10, 282],⟨areaIndex (0,1,4),true,(119197/1000000)⟩⟩, .regular ⟨.polynomial 1,[34, 45, 326, 11, 281],⟨areaIndex (1,2,3),true,(5573/40000)⟩⟩,
   .regular ⟨.polynomial 51,[8, 324, 339, 11, 31],⟨areaIndex (3,5,7),true,(166159/1000000)⟩⟩, .regular ⟨.polynomial 4,[1, 4, 13, 315, 239],⟨areaIndex (1,3,9),true,(162233/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(162233/1000000)⟩, ⟨areaIndex (3,5,7),true,(166159/1000000)⟩, ⟨areaIndex (1,2,3),true,(5573/40000)⟩,
   ⟨areaIndex (0,1,4),true,(119197/1000000)⟩, ⟨areaIndex (3,5,9),true,(100203/250000)⟩, ⟨areaIndex (3,4,9),true,(355021/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(46421/125000)⟩, ⟨areaIndex (2,3,8),true,(667/2000)⟩, ⟨areaIndex (1,4,7),true,(183473/500000)⟩,
   ⟨areaIndex (0,5,7),true,(325129/1000000)⟩, ⟨areaIndex (0,3,5),true,(97651/250000)⟩, ⟨areaIndex (0,1,3),true,(198197/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 52,[3, 308, 338, 14, 32],⟨areaIndex (1,4,5),true,(32357/250000)⟩⟩, .regular ⟨.polynomial 53,[38, 341, 315, 12, 323, 40, 33],⟨areaIndex (1,2,8),true,(87529/500000)⟩⟩,
   .regular ⟨.polynomial 54,[1, 342, 303, 13, 324, 12, 34],⟨areaIndex (1,5,8),true,(28071/200000)⟩⟩, .regular ⟨.polynomial 55,[11, 343, 22, 14, 325, 344, 35],⟨areaIndex (1,7,8),true,(76359/500000)⟩⟩,
   .regular ⟨.polynomial 57,[5, 326, 19, 18, 309, 3, 31],⟨areaIndex (3,5,8),true,(171503/1000000)⟩⟩, .regular ⟨.polynomial 10,[9, 3, 11, 41, 321, 2, 247],⟨areaIndex (1,8,9),true,(228469/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[17, 23, 16, 35, 353, 324, 292],⟨areaIndex (0,2,7),true,(209569/1000000)⟩⟩, .regular ⟨.polynomial 63,[18, 308, 17, 329, 354, 27, 293],⟨areaIndex (0,4,8),true,(93113/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[316, 31, 323, 312, 20, 307, 248],⟨areaIndex (5,7,9),true,(141977/1000000)⟩⟩, .regular ⟨.polynomial 19,[2, 350, 327],⟨areaIndex (0,2,3),true,(395569/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[350, 2, 30],⟨areaIndex (0,3,4),true,(12203/31250)⟩⟩, .regular ⟨.polynomial 21,[351, 32, 6],⟨areaIndex (0,3,5),true,(393501/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(393501/1000000)⟩, ⟨areaIndex (0,3,4),true,(12203/31250)⟩, ⟨areaIndex (0,2,3),true,(395569/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(141977/1000000)⟩, ⟨areaIndex (0,4,8),true,(93113/1000000)⟩, ⟨areaIndex (0,2,7),true,(209569/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(228469/1000000)⟩, ⟨areaIndex (3,5,8),true,(171503/1000000)⟩, ⟨areaIndex (1,7,8),true,(76359/500000)⟩,
   ⟨areaIndex (1,5,8),true,(28071/200000)⟩, ⟨areaIndex (1,2,8),true,(87529/500000)⟩, ⟨areaIndex (1,4,5),true,(32357/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 22,[10, 334, 326],⟨areaIndex (1,2,4),true,(180529/500000)⟩⟩, .regular ⟨.polynomial 59,[339, 9, 318],⟨areaIndex (1,3,8),true,(169359/500000)⟩⟩,
   .regular ⟨.polynomial 60,[336, 10, 33],⟨areaIndex (1,4,7),true,(371753/1000000)⟩⟩, .regular ⟨.polynomial 25,[12, 11, 30],⟨areaIndex (1,5,7),true,(99051/250000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (0,1,3),false,(19047/31250)⟩⟩, .regular ⟨.polynomial 28,[28],⟨areaIndex (0,3,4),false,(301803/500000)⟩⟩,
   .regular ⟨.polynomial 29,[21],⟨areaIndex (1,3,4),false,(880803/1000000)⟩⟩, .support 62 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [37, 47] ⟨areaIndex (0,1,9),true,(100783/1000000)⟩,
   .support 31 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [7, 47] ⟨areaIndex (1,2,7),true,(37607/250000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[4, 347, 362, 39, 1, 314],⟨areaIndex (0,7,9),false,(16611/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[5, 348, 363, 40, 25, 3],⟨areaIndex (1,4,7),false,(23753/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[6, 349, 364, 41, 370, 309],⟨areaIndex (1,5,7),false,(336907/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(336907/500000)⟩, ⟨areaIndex (1,4,7),false,(23753/40000)⟩, ⟨areaIndex (0,7,9),false,(16611/31250)⟩,
   ⟨areaIndex (1,2,7),true,(37607/250000)⟩, ⟨areaIndex (0,1,9),true,(100783/1000000)⟩, ⟨areaIndex (1,3,4),false,(880803/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(301803/500000)⟩, ⟨areaIndex (0,1,3),false,(19047/31250)⟩, ⟨areaIndex (1,5,7),true,(99051/250000)⟩,
   ⟨areaIndex (1,4,7),true,(371753/1000000)⟩, ⟨areaIndex (1,3,8),true,(169359/500000)⟩, ⟨areaIndex (1,2,4),true,(180529/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[7, 350, 365, 42, 13, 38],⟨areaIndex (3,4,7),true,(8517/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[8, 351, 366, 43, 13, 38],⟨areaIndex (3,5,7),true,(20913/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[312, 0, 10, 352, 355, 342, 32],⟨areaIndex (2,7,9),true,(23829/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[313, 22, 24, 13, 356, 343, 33],⟨areaIndex (2,8,9),true,(2941/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[5, 47, 24, 350, 375, 366, 37],⟨areaIndex (0,5,8),true,(64677/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[5, 44, 25, 26, 43, 337, 4],⟨areaIndex (3,4,8),true,(25747/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[313, 327, 24, 27, 15, 254, 329],⟨areaIndex (4,7,8),true,(31717/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[273, 5, 48, 349, 381, 42, 378],⟨areaIndex (0,1,7),true,(212467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[309, 331, 336, 7, 44, 347, 38],⟨areaIndex (2,5,7),true,(358487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[310, 332, 337, 8, 40, 347, 5],⟨areaIndex (2,7,8),true,(743/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[311, 333, 338, 9, 29, 335, 331],⟨areaIndex (5,7,8),true,(103519/1000000)⟩⟩, .regular ⟨.polynomial 34,[340, 4],⟨areaIndex (1,3,4),true,(363359/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(363359/500000)⟩, ⟨areaIndex (5,7,8),true,(103519/1000000)⟩, ⟨areaIndex (2,7,8),true,(743/5000)⟩,
   ⟨areaIndex (2,5,7),true,(358487/1000000)⟩, ⟨areaIndex (0,1,7),true,(212467/1000000)⟩, ⟨areaIndex (4,7,8),true,(31717/250000)⟩,
   ⟨areaIndex (3,4,8),true,(25747/125000)⟩, ⟨areaIndex (0,5,8),true,(64677/500000)⟩, ⟨areaIndex (2,8,9),true,(2941/15625)⟩,
   ⟨areaIndex (2,7,9),true,(23829/200000)⟩, ⟨areaIndex (3,5,7),true,(20913/125000)⟩, ⟨areaIndex (3,4,7),true,(8517/50000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 35,[341, 1],⟨areaIndex (1,3,5),true,(703369/1000000)⟩⟩, .regular ⟨.polynomial 36,[342, 2],⟨areaIndex (2,3,5),true,(703369/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 379, 364],⟨areaIndex (0,1,3),true,(398467/1000000)⟩⟩, .regular ⟨.polynomial 40,[379, 10, 34],⟨areaIndex (0,3,5),true,(393857/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 372, 5],⟨areaIndex (0,5,7),true,(325873/1000000)⟩⟩, .regular ⟨.polynomial 44,[363, 37, 10],⟨areaIndex (1,4,7),true,(186293/500000)⟩⟩,
   .regular ⟨.polynomial 46,[360, 8, 347],⟨areaIndex (2,3,8),true,(1673/5000)⟩⟩, .regular ⟨.polynomial 47,[355, 15, 340],⟨areaIndex (2,5,9),true,(23389/62500)⟩⟩,
   .regular ⟨.polynomial 48,[19, 348, 343],⟨areaIndex (3,4,9),true,(17817/50000)⟩⟩, .regular ⟨.polynomial 49,[19, 349, 36],⟨areaIndex (3,5,9),true,(402281/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[7, 45, 393, 10, 332],⟨areaIndex (0,1,4),true,(6017/50000)⟩⟩, .regular ⟨.polynomial 1,[34, 47, 376, 11, 331],⟨areaIndex (1,2,3),true,(14107/100000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(14107/100000)⟩, ⟨areaIndex (0,1,4),true,(6017/50000)⟩, ⟨areaIndex (3,5,9),true,(402281/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(17817/50000)⟩, ⟨areaIndex (2,5,9),true,(23389/62500)⟩, ⟨areaIndex (2,3,8),true,(1673/5000)⟩,
   ⟨areaIndex (1,4,7),true,(186293/500000)⟩, ⟨areaIndex (0,5,7),true,(325873/1000000)⟩, ⟨areaIndex (0,3,5),true,(393857/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(398467/1000000)⟩, ⟨areaIndex (2,3,5),true,(703369/1000000)⟩, ⟨areaIndex (1,3,5),true,(703369/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 51,[8, 374, 389, 11, 31],⟨areaIndex (3,5,7),true,(83709/500000)⟩⟩, .regular ⟨.polynomial 4,[1, 4, 13, 365, 289],⟨areaIndex (1,3,9),true,(81729/500000)⟩⟩,
   .regular ⟨.polynomial 52,[3, 358, 388, 14, 32],⟨areaIndex (1,4,5),true,(130509/1000000)⟩⟩, .regular ⟨.polynomial 53,[38, 391, 365, 12, 373, 41, 33],⟨areaIndex (1,2,8),true,(177969/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[1, 392, 353, 13, 374, 12, 34],⟨areaIndex (1,5,8),true,(17773/125000)⟩⟩, .regular ⟨.polynomial 55,[11, 393, 22, 14, 375, 394, 35],⟨areaIndex (1,7,8),true,(31097/200000)⟩⟩,
   .regular ⟨.polynomial 57,[5, 376, 19, 18, 359, 3, 31],⟨areaIndex (3,5,8),true,(5417/31250)⟩⟩, .regular ⟨.polynomial 10,[9, 3, 11, 41, 371, 2, 297],⟨areaIndex (1,8,9),true,(116633/500000)⟩⟩,
   .regular ⟨.polynomial 58,[17, 23, 16, 35, 403, 374, 342],⟨areaIndex (0,2,7),true,(212833/1000000)⟩⟩, .regular ⟨.polynomial 63,[18, 358, 17, 379, 404, 27, 343],⟨areaIndex (0,4,8),true,(93763/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[366, 31, 373, 362, 20, 357, 298],⟨areaIndex (5,7,9),true,(142081/1000000)⟩⟩, .regular ⟨.polynomial 19,[2, 400, 377],⟨areaIndex (0,2,3),true,(398833/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(398833/1000000)⟩, ⟨areaIndex (5,7,9),true,(142081/1000000)⟩, ⟨areaIndex (0,4,8),true,(93763/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(212833/1000000)⟩, ⟨areaIndex (1,8,9),true,(116633/500000)⟩, ⟨areaIndex (3,5,8),true,(5417/31250)⟩,
   ⟨areaIndex (1,7,8),true,(31097/200000)⟩, ⟨areaIndex (1,5,8),true,(17773/125000)⟩, ⟨areaIndex (1,2,8),true,(177969/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(130509/1000000)⟩, ⟨areaIndex (1,3,9),true,(81729/500000)⟩, ⟨areaIndex (3,5,7),true,(83709/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 20,[400, 2, 30],⟨areaIndex (0,3,4),true,(392739/1000000)⟩⟩, .regular ⟨.polynomial 21,[401, 32, 6],⟨areaIndex (0,3,5),true,(197849/500000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 384, 376],⟨areaIndex (1,2,4),true,(363969/1000000)⟩⟩, .regular ⟨.polynomial 59,[389, 9, 368],⟨areaIndex (1,3,8),true,(68297/200000)⟩⟩,
   .regular ⟨.polynomial 60,[386, 10, 33],⟨areaIndex (1,4,7),true,(375353/1000000)⟩⟩, .regular ⟨.polynomial 25,[12, 11, 30],⟨areaIndex (1,5,7),true,(100297/250000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (0,1,3),false,(607261/1000000)⟩⟩, .regular ⟨.polynomial 28,[28],⟨areaIndex (0,3,4),false,(601533/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[21],⟨areaIndex (1,3,4),false,(43983/50000)⟩⟩, .support 62 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [37, 47] ⟨areaIndex (0,1,9),true,(25517/250000)⟩,
   .support 31 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [7, 47] ⟨areaIndex (1,2,7),true,(76347/500000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[4, 397, 412, 39, 1, 364],⟨areaIndex (0,7,9),false,(530411/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,7,9),false,(530411/1000000)⟩, ⟨areaIndex (1,2,7),true,(76347/500000)⟩, ⟨areaIndex (0,1,9),true,(25517/250000)⟩,
   ⟨areaIndex (1,3,4),false,(43983/50000)⟩, ⟨areaIndex (0,3,4),false,(601533/1000000)⟩, ⟨areaIndex (0,1,3),false,(607261/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(100297/250000)⟩, ⟨areaIndex (1,4,7),true,(375353/1000000)⟩, ⟨areaIndex (1,3,8),true,(68297/200000)⟩,
   ⟨areaIndex (1,2,4),true,(363969/1000000)⟩, ⟨areaIndex (0,3,5),true,(197849/500000)⟩, ⟨areaIndex (0,3,4),true,(392739/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[5, 398, 413, 40, 25, 3],⟨areaIndex (1,4,7),false,(591797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[6, 399, 414, 41, 420, 359],⟨areaIndex (1,5,7),false,(336323/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[7, 400, 415, 42, 13, 38],⟨areaIndex (3,4,7),true,(171441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[8, 401, 416, 43, 13, 38],⟨areaIndex (3,5,7),true,(84159/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[362, 0, 10, 402, 405, 392, 32],⟨areaIndex (2,7,9),true,(119413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[363, 22, 24, 13, 406, 393, 33],⟨areaIndex (2,8,9),true,(189987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[5, 47, 24, 400, 425, 416, 37],⟨areaIndex (0,5,8),true,(25919/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[5, 44, 25, 26, 43, 387, 4],⟨areaIndex (3,4,8),true,(51777/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[363, 377, 24, 27, 15, 304, 379],⟨areaIndex (4,7,8),true,(127359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[323, 5, 48, 399, 431, 42, 428],⟨areaIndex (0,1,7),true,(106867/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[359, 381, 386, 7, 44, 397, 38],⟨areaIndex (2,5,7),true,(359391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[360, 382, 387, 8, 40, 397, 5],⟨areaIndex (2,7,8),true,(74667/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(74667/500000)⟩, ⟨areaIndex (2,5,7),true,(359391/1000000)⟩, ⟨areaIndex (0,1,7),true,(106867/500000)⟩,
   ⟨areaIndex (4,7,8),true,(127359/1000000)⟩, ⟨areaIndex (3,4,8),true,(51777/250000)⟩, ⟨areaIndex (0,5,8),true,(25919/200000)⟩,
   ⟨areaIndex (2,8,9),true,(189987/1000000)⟩, ⟨areaIndex (2,7,9),true,(119413/1000000)⟩, ⟨areaIndex (3,5,7),true,(84159/500000)⟩,
   ⟨areaIndex (3,4,7),true,(171441/1000000)⟩, ⟨areaIndex (1,5,7),false,(336323/500000)⟩, ⟨areaIndex (1,4,7),false,(591797/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[361, 383, 388, 9, 29, 385, 381],⟨areaIndex (5,7,8),true,(51883/500000)⟩⟩, .regular ⟨.polynomial 34,[390, 4],⟨areaIndex (1,3,4),true,(727209/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[391, 1],⟨areaIndex (1,3,5),true,(10994/15625)⟩⟩, .regular ⟨.polynomial 36,[392, 2],⟨areaIndex (2,3,5),true,(10994/15625)⟩⟩,
   .regular ⟨.polynomial 37,[6, 429, 414],⟨areaIndex (0,1,3),true,(199867/500000)⟩⟩, .regular ⟨.polynomial 39,[429, 31, 9],⟨areaIndex (0,3,4),true,(393871/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[430, 11, 35],⟨areaIndex (0,3,5),true,(395939/1000000)⟩⟩, .regular ⟨.polynomial 42,[12, 423, 6],⟨areaIndex (0,5,7),true,(326361/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[414, 38, 11],⟨areaIndex (1,4,7),true,(93961/250000)⟩⟩, .regular ⟨.polynomial 46,[411, 9, 398],⟨areaIndex (2,3,8),true,(167667/500000)⟩⟩,
   .regular ⟨.polynomial 47,[406, 16, 391],⟨areaIndex (2,5,9),true,(375987/1000000)⟩⟩, .regular ⟨.polynomial 48,[20, 399, 394],⟨areaIndex (3,4,9),true,(357441/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(357441/1000000)⟩, ⟨areaIndex (2,5,9),true,(375987/1000000)⟩, ⟨areaIndex (2,3,8),true,(167667/500000)⟩,
   ⟨areaIndex (1,4,7),true,(93961/250000)⟩, ⟨areaIndex (0,5,7),true,(326361/1000000)⟩, ⟨areaIndex (0,3,5),true,(395939/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(393871/1000000)⟩, ⟨areaIndex (0,1,3),true,(199867/500000)⟩, ⟨areaIndex (2,3,5),true,(10994/15625)⟩,
   ⟨areaIndex (1,3,5),true,(10994/15625)⟩, ⟨areaIndex (1,3,4),true,(727209/1000000)⟩, ⟨areaIndex (5,7,8),true,(51883/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 49,[20, 400, 37],⟨areaIndex (3,5,9),true,(403399/1000000)⟩⟩, .regular ⟨.polynomial 61,[8, 46, 444, 11, 383],⟨areaIndex (0,1,4),true,(30247/250000)⟩⟩,
   .regular ⟨.polynomial 1,[35, 48, 427, 12, 382],⟨areaIndex (1,2,3),true,(35537/250000)⟩⟩, .regular ⟨.polynomial 3,[9, 425, 440, 13, 32],⟨areaIndex (3,4,7),true,(171689/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 426, 441, 13, 33],⟨areaIndex (3,5,7),true,(168393/1000000)⟩⟩, .regular ⟨.polynomial 4,[2, 5, 15, 417, 341],⟨areaIndex (1,3,9),true,(164271/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[4, 410, 440, 16, 34],⟨areaIndex (1,4,5),true,(26227/200000)⟩⟩, .regular ⟨.polynomial 53,[40, 443, 417, 14, 425, 43, 35],⟨areaIndex (1,2,8),true,(179733/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[1, 444, 405, 15, 426, 13, 36],⟨areaIndex (1,5,8),true,(143289/1000000)⟩⟩, .regular ⟨.polynomial 55,[12, 445, 24, 16, 427, 446, 37],⟨areaIndex (1,7,8),true,(78559/500000)⟩⟩,
   .regular ⟨.polynomial 57,[5, 428, 21, 20, 411, 3, 33],⟨areaIndex (3,5,8),true,(174579/1000000)⟩⟩, .regular ⟨.polynomial 10,[10, 3, 12, 43, 423, 2, 349],⟨areaIndex (1,8,9),true,(236189/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(236189/1000000)⟩, ⟨areaIndex (3,5,8),true,(174579/1000000)⟩, ⟨areaIndex (1,7,8),true,(78559/500000)⟩,
   ⟨areaIndex (1,5,8),true,(143289/1000000)⟩, ⟨areaIndex (1,2,8),true,(179733/1000000)⟩, ⟨areaIndex (1,4,5),true,(26227/200000)⟩,
   ⟨areaIndex (1,3,9),true,(164271/1000000)⟩, ⟨areaIndex (3,5,7),true,(168393/1000000)⟩, ⟨areaIndex (3,4,7),true,(171689/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(35537/250000)⟩, ⟨areaIndex (0,1,4),true,(30247/250000)⟩, ⟨areaIndex (3,5,9),true,(403399/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 58,[19, 25, 17, 37, 455, 426, 394],⟨areaIndex (0,2,7),true,(214879/1000000)⟩⟩, .regular ⟨.polynomial 64,[20, 421, 18, 5, 456, 15, 395],⟨areaIndex (0,2,8),true,(140909/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[22, 409, 15, 10, 426, 334, 354],⟨areaIndex (2,4,7),true,(89683/500000)⟩⟩, .regular ⟨.polynomial 63,[22, 412, 20, 433, 458, 31, 397],⟨areaIndex (0,4,8),true,(11773/125000)⟩⟩,
   .regular ⟨.polynomial 15,[13, 411, 26, 35, 49, 416, 352],⟨areaIndex (1,7,9),true,(46431/250000)⟩⟩, .regular ⟨.polynomial 16,[421, 36, 428, 417, 25, 412, 353],⟨areaIndex (5,7,9),true,(142147/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 455, 432],⟨areaIndex (0,2,3),true,(400879/1000000)⟩⟩, .regular ⟨.polynomial 65,[5, 3, 429],⟨areaIndex (0,2,4),true,(328093/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[456, 4, 36],⟨areaIndex (0,3,4),true,(98573/250000)⟩⟩, .regular ⟨.polynomial 21,[457, 38, 10],⟨areaIndex (0,3,5),true,(198587/500000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 440, 432],⟨areaIndex (1,2,4),true,(365733/1000000)⟩⟩, .regular ⟨.polynomial 59,[445, 13, 424],⟨areaIndex (1,3,8),true,(171559/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(171559/500000)⟩, ⟨areaIndex (1,2,4),true,(365733/1000000)⟩, ⟨areaIndex (0,3,5),true,(198587/500000)⟩,
   ⟨areaIndex (0,3,4),true,(98573/250000)⟩, ⟨areaIndex (0,2,4),true,(328093/1000000)⟩, ⟨areaIndex (0,2,3),true,(400879/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(142147/1000000)⟩, ⟨areaIndex (1,7,9),true,(46431/250000)⟩, ⟨areaIndex (0,4,8),true,(11773/125000)⟩,
   ⟨areaIndex (2,4,7),true,(89683/500000)⟩, ⟨areaIndex (0,2,8),true,(140909/1000000)⟩, ⟨areaIndex (0,2,7),true,(214879/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 60,[442, 14, 39],⟨areaIndex (1,4,7),true,(377477/1000000)⟩⟩, .regular ⟨.polynomial 25,[16, 15, 36],⟨areaIndex (1,5,7),true,(404173/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (0,1,3),false,(151427/250000)⟩⟩, .regular ⟨.polynomial 28,[34],⟨areaIndex (0,3,4),false,(300133/500000)⟩⟩,
   .regular ⟨.polynomial 29,[26],⟨areaIndex (1,3,4),false,(219753/250000)⟩⟩, .support 62 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [43, 53] ⟨areaIndex (0,1,9),true,(20583/200000)⟩,
   .support 31 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [7, 53] ⟨areaIndex (1,2,7),true,(154159/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[4, 453, 468, 45, 1, 420],⟨areaIndex (0,7,9),false,(529623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[5, 454, 469, 46, 30, 3],⟨areaIndex (1,4,7),false,(59051/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[6, 455, 470, 47, 476, 415],⟨areaIndex (1,5,7),false,(83979/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[7, 456, 471, 48, 13, 44],⟨areaIndex (3,4,7),true,(86097/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[8, 457, 472, 49, 13, 44],⟨areaIndex (3,5,7),true,(84507/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(84507/500000)⟩, ⟨areaIndex (3,4,7),true,(86097/500000)⟩, ⟨areaIndex (1,5,7),false,(83979/125000)⟩,
   ⟨areaIndex (1,4,7),false,(59051/100000)⟩, ⟨areaIndex (0,7,9),false,(529623/1000000)⟩, ⟨areaIndex (1,2,7),true,(154159/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(20583/200000)⟩, ⟨areaIndex (1,3,4),false,(219753/250000)⟩, ⟨areaIndex (0,3,4),false,(300133/500000)⟩,
   ⟨areaIndex (0,1,3),false,(151427/250000)⟩, ⟨areaIndex (1,5,7),true,(404173/1000000)⟩, ⟨areaIndex (1,4,7),true,(377477/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[421, 446, 454, 28, 19, 55, 431],⟨areaIndex (7,8,9),true,(1341/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[419, 1, 11, 459, 462, 449, 38],⟨areaIndex (2,7,9),true,(119579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[420, 27, 29, 14, 463, 450, 39],⟨areaIndex (2,8,9),true,(191061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[6, 54, 29, 457, 482, 473, 43],⟨areaIndex (0,5,8),true,(16219/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[6, 51, 30, 31, 50, 444, 5],⟨areaIndex (3,4,8),true,(41569/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[420, 434, 29, 32, 16, 361, 436],⟨areaIndex (4,7,8),true,(127651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[380, 6, 55, 456, 488, 49, 485],⟨areaIndex (0,1,7),true,(10727/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[416, 438, 443, 8, 51, 454, 44],⟨areaIndex (2,5,7),true,(71993/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[417, 439, 444, 9, 46, 454, 5],⟨areaIndex (2,7,8),true,(37451/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[418, 440, 445, 10, 34, 442, 438],⟨areaIndex (5,7,8),true,(25983/250000)⟩⟩,
   .regular ⟨.polynomial 34,[447, 4],⟨areaIndex (1,3,4),true,(727501/1000000)⟩⟩, .regular ⟨.polynomial 35,[448, 1],⟨areaIndex (1,3,5),true,(351891/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(351891/500000)⟩, ⟨areaIndex (1,3,4),true,(727501/1000000)⟩, ⟨areaIndex (5,7,8),true,(25983/250000)⟩,
   ⟨areaIndex (2,7,8),true,(37451/250000)⟩, ⟨areaIndex (2,5,7),true,(71993/200000)⟩, ⟨areaIndex (0,1,7),true,(10727/50000)⟩,
   ⟨areaIndex (4,7,8),true,(127651/1000000)⟩, ⟨areaIndex (3,4,8),true,(41569/200000)⟩, ⟨areaIndex (0,5,8),true,(16219/125000)⟩,
   ⟨areaIndex (2,8,9),true,(191061/1000000)⟩, ⟨areaIndex (2,7,9),true,(119579/1000000)⟩, ⟨areaIndex (7,8,9),true,(1341/12500)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 36,[449, 2],⟨areaIndex (2,3,5),true,(351891/500000)⟩⟩, .regular ⟨.polynomial 37,[6, 486, 471],⟨areaIndex (0,1,3),true,(20027/50000)⟩⟩,
   .regular ⟨.polynomial 39,[486, 34, 9],⟨areaIndex (0,3,4),true,(395029/1000000)⟩⟩, .regular ⟨.polynomial 40,[487, 11, 40],⟨areaIndex (0,3,5),true,(397331/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[12, 480, 6],⟨areaIndex (0,5,7),true,(81671/250000)⟩⟩, .regular ⟨.polynomial 44,[471, 43, 11],⟨areaIndex (1,4,7),true,(377769/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[468, 39, 19],⟨areaIndex (2,3,4),true,(5557/12500)⟩⟩, .regular ⟨.polynomial 46,[469, 10, 456],⟨areaIndex (2,3,8),true,(83951/250000)⟩⟩,
   .regular ⟨.polynomial 47,[464, 17, 449],⟨areaIndex (2,5,9),true,(377061/1000000)⟩⟩, .regular ⟨.polynomial 48,[22, 457, 452],⟨areaIndex (3,4,9),true,(179097/500000)⟩⟩,
   .regular ⟨.polynomial 49,[22, 458, 40],⟨areaIndex (3,5,9),true,(404161/1000000)⟩⟩, .regular ⟨.polynomial 50,[460, 459, 22],⟨areaIndex (3,8,9),true,(1833/6250)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(1833/6250)⟩, ⟨areaIndex (3,5,9),true,(404161/1000000)⟩, ⟨areaIndex (3,4,9),true,(179097/500000)⟩,
   ⟨areaIndex (2,5,9),true,(377061/1000000)⟩, ⟨areaIndex (2,3,8),true,(83951/250000)⟩, ⟨areaIndex (2,3,4),true,(5557/12500)⟩,
   ⟨areaIndex (1,4,7),true,(377769/1000000)⟩, ⟨areaIndex (0,5,7),true,(81671/250000)⟩, ⟨areaIndex (0,3,5),true,(397331/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(395029/1000000)⟩, ⟨areaIndex (0,1,3),true,(20027/50000)⟩, ⟨areaIndex (2,3,5),true,(351891/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 61,[10, 53, 503, 13, 442],⟨areaIndex (0,1,4),true,(971/8000)⟩⟩, .regular ⟨.polynomial 1,[38, 55, 486, 14, 441],⟨areaIndex (1,2,3),true,(142833/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[11, 484, 499, 15, 35],⟨areaIndex (3,4,7),true,(2693/15625)⟩⟩, .regular ⟨.polynomial 51,[11, 485, 500, 15, 36],⟨areaIndex (3,5,7),true,(21133/125000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 6, 17, 476, 400],⟨areaIndex (1,3,9),true,(82399/500000)⟩⟩, .regular ⟨.polynomial 52,[4, 469, 499, 18, 37],⟨areaIndex (1,4,5),true,(131517/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[43, 502, 476, 16, 484, 47, 38],⟨areaIndex (1,2,8),true,(45207/250000)⟩⟩, .regular ⟨.polynomial 54,[1, 503, 464, 17, 485, 15, 39],⟨areaIndex (1,5,8),true,(143991/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[14, 504, 26, 18, 486, 505, 40],⟨areaIndex (1,7,8),true,(79057/500000)⟩⟩, .regular ⟨.polynomial 57,[5, 487, 23, 22, 470, 3, 36],⟨areaIndex (3,5,8),true,(175381/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[11, 3, 13, 46, 482, 2, 408],⟨areaIndex (1,8,9),true,(237983/1000000)⟩⟩, .regular ⟨.polynomial 58,[21, 27, 19, 40, 514, 485, 453],⟨areaIndex (0,2,7),true,(108103/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(108103/500000)⟩, ⟨areaIndex (1,8,9),true,(237983/1000000)⟩, ⟨areaIndex (3,5,8),true,(175381/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(79057/500000)⟩, ⟨areaIndex (1,5,8),true,(143991/1000000)⟩, ⟨areaIndex (1,2,8),true,(45207/250000)⟩,
   ⟨areaIndex (1,4,5),true,(131517/1000000)⟩, ⟨areaIndex (1,3,9),true,(82399/500000)⟩, ⟨areaIndex (3,5,7),true,(21133/125000)⟩,
   ⟨areaIndex (3,4,7),true,(2693/15625)⟩, ⟨areaIndex (1,2,3),true,(142833/1000000)⟩, ⟨areaIndex (0,1,4),true,(971/8000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 64,[22, 480, 20, 5, 515, 16, 454],⟨areaIndex (0,2,8),true,(141721/1000000)⟩⟩, .regular ⟨.polynomial 12,[24, 468, 16, 10, 485, 393, 413],⟨areaIndex (2,4,7),true,(89969/500000)⟩⟩,
   .regular ⟨.polynomial 63,[24, 471, 22, 492, 517, 33, 456],⟨areaIndex (0,4,8),true,(4723/50000)⟩⟩, .regular ⟨.polynomial 67,[56, 470, 24, 37, 55, 475, 411],⟨areaIndex (0,7,9),true,(19943/125000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 471, 29, 38, 53, 476, 412],⟨areaIndex (1,7,9),true,(37251/200000)⟩⟩, .regular ⟨.polynomial 16,[481, 39, 488, 477, 28, 472, 413],⟨areaIndex (5,7,9),true,(14219/100000)⟩⟩,
   .regular ⟨.polynomial 17,[23, 471, 482, 39, 489, 18, 416],⟨areaIndex (4,8,9),true,(155389/1000000)⟩⟩, .regular ⟨.polynomial 19,[7, 516, 493],⟨areaIndex (0,2,3),true,(201103/500000)⟩⟩,
   .regular ⟨.polynomial 65,[7, 5, 490],⟨areaIndex (0,2,4),true,(329181/1000000)⟩⟩, .regular ⟨.polynomial 20,[517, 6, 40],⟨areaIndex (0,3,4),true,(79061/200000)⟩⟩,
   .regular ⟨.polynomial 21,[518, 42, 12],⟨areaIndex (0,3,5),true,(398133/1000000)⟩⟩, .regular ⟨.polynomial 68,[520, 7, 483],⟨areaIndex (0,3,9),true,(43193/125000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(43193/125000)⟩, ⟨areaIndex (0,3,5),true,(398133/1000000)⟩, ⟨areaIndex (0,3,4),true,(79061/200000)⟩,
   ⟨areaIndex (0,2,4),true,(329181/1000000)⟩, ⟨areaIndex (0,2,3),true,(201103/500000)⟩, ⟨areaIndex (4,8,9),true,(155389/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(14219/100000)⟩, ⟨areaIndex (1,7,9),true,(37251/200000)⟩, ⟨areaIndex (0,7,9),true,(19943/125000)⟩,
   ⟨areaIndex (0,4,8),true,(4723/50000)⟩, ⟨areaIndex (2,4,7),true,(89969/500000)⟩, ⟨areaIndex (0,2,8),true,(141721/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 22,[17, 502, 494],⟨areaIndex (1,2,4),true,(91707/250000)⟩⟩, .regular ⟨.polynomial 59,[507, 16, 486],⟨areaIndex (1,3,8),true,(172057/500000)⟩⟩,
   .regular ⟨.polynomial 60,[504, 17, 44],⟨areaIndex (1,4,7),true,(75753/200000)⟩⟩, .regular ⟨.polynomial 24,[505, 16, 8],⟨areaIndex (1,4,9),true,(121593/250000)⟩⟩,
   .regular ⟨.polynomial 25,[20, 19, 42],⟨areaIndex (1,5,7),true,(406037/1000000)⟩⟩, .regular ⟨.polynomial 26,[503, 15, 26],⟨areaIndex (2,3,4),true,(44529/100000)⟩⟩,
   .regular ⟨.polynomial 28,[8],⟨areaIndex (0,1,3),false,(120939/200000)⟩⟩, .regular ⟨.polynomial 28,[41],⟨areaIndex (0,3,4),false,(29973/50000)⟩⟩,
   .regular ⟨.polynomial 29,[45],⟨areaIndex (0,1,4),false,(272499/1000000)⟩⟩, .regular ⟨.polynomial 29,[32],⟨areaIndex (1,3,4),false,(7029/8000)⟩⟩,
   .support 62 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [51, 62] ⟨areaIndex (0,1,9),true,(103469/1000000)⟩, .support 31 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [10, 62] ⟨areaIndex (1,2,7),true,(77541/500000)⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(77541/500000)⟩, ⟨areaIndex (0,1,9),true,(103469/1000000)⟩, ⟨areaIndex (1,3,4),false,(7029/8000)⟩,
   ⟨areaIndex (0,1,4),false,(272499/1000000)⟩, ⟨areaIndex (0,3,4),false,(29973/50000)⟩, ⟨areaIndex (0,1,3),false,(120939/200000)⟩,
   ⟨areaIndex (2,3,4),true,(44529/100000)⟩, ⟨areaIndex (1,5,7),true,(406037/1000000)⟩, ⟨areaIndex (1,4,9),true,(121593/250000)⟩,
   ⟨areaIndex (1,4,7),true,(75753/200000)⟩, ⟨areaIndex (1,3,8),true,(172057/500000)⟩, ⟨areaIndex (1,2,4),true,(91707/250000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 33,[6],⟨areaIndex (2,4,5),false,(55471/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[6, 519, 534, 54, 2, 486],⟨areaIndex (0,7,9),false,(264553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[7, 520, 535, 55, 37, 4],⟨areaIndex (1,4,7),false,(589699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[8, 521, 536, 56, 542, 481],⟨areaIndex (1,5,7),false,(335649/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[9, 522, 537, 57, 18, 53],⟨areaIndex (3,4,7),true,(172683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[10, 523, 538, 58, 18, 53],⟨areaIndex (3,5,7),true,(16947/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[487, 512, 520, 35, 25, 64, 497],⟨areaIndex (7,8,9),true,(107363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[485, 1, 14, 525, 528, 515, 46],⟨areaIndex (2,7,9),true,(119679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[486, 34, 36, 18, 529, 516, 47],⟨areaIndex (2,8,9),true,(191719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[6, 63, 36, 523, 548, 539, 52],⟨areaIndex (0,5,8),true,(129853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[6, 60, 37, 38, 59, 510, 5],⟨areaIndex (3,4,8),true,(104163/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[486, 500, 36, 39, 20, 427, 502],⟨areaIndex (4,7,8),true,(127829/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(127829/1000000)⟩, ⟨areaIndex (3,4,8),true,(104163/500000)⟩, ⟨areaIndex (0,5,8),true,(129853/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(191719/1000000)⟩, ⟨areaIndex (2,7,9),true,(119679/1000000)⟩, ⟨areaIndex (7,8,9),true,(107363/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(16947/100000)⟩, ⟨areaIndex (3,4,7),true,(172683/1000000)⟩, ⟨areaIndex (1,5,7),false,(335649/500000)⟩,
   ⟨areaIndex (1,4,7),false,(589699/1000000)⟩, ⟨areaIndex (0,7,9),false,(264553/500000)⟩, ⟨areaIndex (2,4,5),false,(55471/100000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[446, 6, 64, 522, 554, 58, 551],⟨areaIndex (0,1,7),true,(107527/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[482, 504, 509, 8, 60, 520, 52],⟨areaIndex (2,5,7),true,(360323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[483, 505, 510, 9, 54, 520, 5],⟨areaIndex (2,7,8),true,(1501/10000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[484, 506, 511, 10, 41, 508, 504],⟨areaIndex (5,7,8),true,(104039/1000000)⟩⟩,
   .support 69 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [55, 15] ⟨areaIndex (2,4,9),true,(26873/125000)⟩, .regular ⟨.polynomial 34,[514, 5],⟨areaIndex (1,3,4),true,(727679/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[515, 2],⟨areaIndex (1,3,5),true,(703889/1000000)⟩⟩, .regular ⟨.polynomial 36,[516, 3],⟨areaIndex (2,3,5),true,(703889/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 553, 538],⟨areaIndex (0,1,3),true,(200527/500000)⟩⟩, .regular ⟨.polynomial 39,[553, 42, 10],⟨areaIndex (0,3,4),true,(197893/500000)⟩⟩,
   .regular ⟨.polynomial 40,[554, 12, 48],⟨areaIndex (0,3,5),true,(199117/500000)⟩⟩, .regular ⟨.polynomial 42,[13, 547, 7],⟨areaIndex (0,5,7),true,(81723/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(81723/250000)⟩, ⟨areaIndex (0,3,5),true,(199117/500000)⟩, ⟨areaIndex (0,3,4),true,(197893/500000)⟩,
   ⟨areaIndex (0,1,3),true,(200527/500000)⟩, ⟨areaIndex (2,3,5),true,(703889/1000000)⟩, ⟨areaIndex (1,3,5),true,(703889/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(727679/1000000)⟩, ⟨areaIndex (2,4,9),true,(26873/125000)⟩, ⟨areaIndex (5,7,8),true,(104039/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(1501/10000)⟩, ⟨areaIndex (2,5,7),true,(360323/1000000)⟩, ⟨areaIndex (0,1,7),true,(107527/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 44,[538, 51, 12],⟨areaIndex (1,4,7),true,(378943/1000000)⟩⟩, .regular ⟨.polynomial 66,[535, 47, 20],⟨areaIndex (2,3,4),true,(445621/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[536, 11, 523],⟨areaIndex (2,3,8),true,(3361/10000)⟩⟩, .regular ⟨.polynomial 47,[531, 18, 516],⟨areaIndex (2,5,9),true,(377719/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[23, 524, 519],⟨areaIndex (3,4,9),true,(358683/1000000)⟩⟩, .regular ⟨.polynomial 49,[23, 525, 47],⟨areaIndex (3,5,9),true,(20233/50000)⟩⟩,
   .regular ⟨.polynomial 50,[527, 526, 23],⟨areaIndex (3,8,9),true,(293363/1000000)⟩⟩, .regular ⟨.polynomial 70,[573, 561, 570, 46, 34],⟨areaIndex (0,2,5),true,(36021/250000)⟩⟩,
   .regular ⟨.polynomial 71,[574, 62, 571, 43, 35],⟨areaIndex (1,2,5),true,(85039/500000)⟩⟩, .regular ⟨.polynomial 61,[12, 63, 572, 15, 511],⟨areaIndex (0,1,4),true,(60807/500000)⟩⟩,
   .regular ⟨.polynomial 61,[37, 512, 573, 16, 13],⟨areaIndex (1,4,5),false,(252019/500000)⟩⟩, .regular ⟨.polynomial 1,[46, 66, 556, 17, 511],⟨areaIndex (1,2,3),true,(143269/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(143269/1000000)⟩, ⟨areaIndex (1,4,5),false,(252019/500000)⟩, ⟨areaIndex (0,1,4),true,(60807/500000)⟩,
   ⟨areaIndex (1,2,5),true,(85039/500000)⟩, ⟨areaIndex (0,2,5),true,(36021/250000)⟩, ⟨areaIndex (3,8,9),true,(293363/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(20233/50000)⟩, ⟨areaIndex (3,4,9),true,(358683/1000000)⟩, ⟨areaIndex (2,5,9),true,(377719/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(3361/10000)⟩, ⟨areaIndex (2,3,4),true,(445621/1000000)⟩, ⟨areaIndex (1,4,7),true,(378943/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 3,[14, 554, 569, 18, 41],⟨areaIndex (3,4,7),true,(34557/200000)⟩⟩, .regular ⟨.polynomial 51,[14, 555, 570, 18, 42],⟨areaIndex (3,5,7),true,(84751/500000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 9, 20, 546, 470],⟨areaIndex (1,3,9),true,(82567/500000)⟩⟩, .regular ⟨.polynomial 52,[5, 539, 569, 21, 43],⟨areaIndex (1,4,5),true,(65879/500000)⟩⟩,
   .regular ⟨.polynomial 72,[547, 11, 23, 540, 472],⟨areaIndex (4,5,9),true,(166527/1000000)⟩⟩, .regular ⟨.polynomial 53,[52, 573, 547, 20, 555, 57, 45],⟨areaIndex (1,2,8),true,(181527/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[2, 574, 535, 21, 556, 19, 46],⟨areaIndex (1,5,8),true,(72221/500000)⟩⟩, .regular ⟨.polynomial 55,[18, 575, 31, 22, 557, 576, 47],⟨areaIndex (1,7,8),true,(158737/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[576, 52, 13, 10, 56, 558, 46],⟨areaIndex (0,8,9),true,(128661/1000000)⟩⟩, .regular ⟨.polynomial 57,[7, 559, 29, 27, 542, 5, 42],⟨areaIndex (3,5,8),true,(175893/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 4, 18, 56, 554, 3, 480],⟨areaIndex (1,8,9),true,(3736/15625)⟩⟩, .regular ⟨.polynomial 58,[26, 33, 24, 47, 586, 557, 525],⟨areaIndex (0,2,7),true,(4341/20000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(4341/20000)⟩, ⟨areaIndex (1,8,9),true,(3736/15625)⟩, ⟨areaIndex (3,5,8),true,(175893/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(128661/1000000)⟩, ⟨areaIndex (1,7,8),true,(158737/1000000)⟩, ⟨areaIndex (1,5,8),true,(72221/500000)⟩,
   ⟨areaIndex (1,2,8),true,(181527/1000000)⟩, ⟨areaIndex (4,5,9),true,(166527/1000000)⟩, ⟨areaIndex (1,4,5),true,(65879/500000)⟩,
   ⟨areaIndex (1,3,9),true,(82567/500000)⟩, ⟨areaIndex (3,5,7),true,(84751/500000)⟩, ⟨areaIndex (3,4,7),true,(34557/200000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 64,[27, 552, 25, 6, 587, 21, 526],⟨areaIndex (0,2,8),true,(142243/1000000)⟩⟩, .regular ⟨.polynomial 63,[28, 542, 26, 563, 588, 38, 527],⟨areaIndex (0,4,8),true,(47319/500000)⟩⟩,
   .regular ⟨.polynomial 67,[66, 541, 28, 42, 65, 546, 482],⟨areaIndex (0,7,9),true,(40009/250000)⟩⟩, .regular ⟨.polynomial 15,[15, 542, 33, 43, 62, 547, 483],⟨areaIndex (1,7,9),true,(186583/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[552, 44, 559, 548, 32, 543, 484],⟨areaIndex (5,7,9),true,(142217/1000000)⟩⟩, .regular ⟨.polynomial 17,[27, 542, 553, 44, 560, 22, 487],⟨areaIndex (4,8,9),true,(15559/100000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 587, 564],⟨areaIndex (0,2,3),true,(8061/20000)⟩⟩, .regular ⟨.polynomial 20,[587, 5, 44],⟨areaIndex (0,3,4),true,(98991/250000)⟩⟩,
   .regular ⟨.polynomial 20,[60, 588, 6],⟨areaIndex (3,4,8),false,(205911/500000)⟩⟩, .regular ⟨.polynomial 21,[589, 47, 11],⟨areaIndex (0,3,5),true,(199373/500000)⟩⟩,
   .regular ⟨.polynomial 68,[591, 7, 554],⟨areaIndex (0,3,9),true,(86509/250000)⟩⟩, .regular ⟨.polynomial 73,[9, 14, 5],⟨areaIndex (0,4,9),true,(378889/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(378889/1000000)⟩, ⟨areaIndex (0,3,9),true,(86509/250000)⟩, ⟨areaIndex (0,3,5),true,(199373/500000)⟩,
   ⟨areaIndex (3,4,8),false,(205911/500000)⟩, ⟨areaIndex (0,3,4),true,(98991/250000)⟩, ⟨areaIndex (0,2,3),true,(8061/20000)⟩,
   ⟨areaIndex (4,8,9),true,(15559/100000)⟩, ⟨areaIndex (5,7,9),true,(142217/1000000)⟩, ⟨areaIndex (1,7,9),true,(186583/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(40009/250000)⟩, ⟨areaIndex (0,4,8),true,(47319/500000)⟩, ⟨areaIndex (0,2,8),true,(142243/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 74,[50, 15, 549],⟨areaIndex (0,5,9),true,(175757/500000)⟩⟩, .regular ⟨.polynomial 22,[19, 575, 567],⟨areaIndex (1,2,4),true,(367527/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[580, 18, 559],⟨areaIndex (1,3,8),true,(344737/1000000)⟩⟩, .regular ⟨.polynomial 60,[577, 19, 51],⟨areaIndex (1,4,7),true,(189783/500000)⟩⟩,
   .regular ⟨.polynomial 24,[578, 540, 10],⟨areaIndex (1,8,9),false,(129143/200000)⟩⟩, .regular ⟨.polynomial 24,[579, 18, 11],⟨areaIndex (1,4,9),true,(243847/500000)⟩⟩,
   .regular ⟨.polynomial 75,[23, 19, 555],⟨areaIndex (1,5,9),true,(238273/500000)⟩⟩, .regular ⟨.polynomial 76,[30, 563, 558],⟨areaIndex (3,4,9),true,(71757/200000)⟩⟩,
   .regular ⟨.polynomial 77,[30, 564, 15],⟨areaIndex (3,5,9),true,(404719/1000000)⟩⟩, .regular ⟨.polynomial 28,[13],⟨areaIndex (0,1,3),false,(151009/250000)⟩⟩,
   .regular ⟨.polynomial 28,[49],⟨areaIndex (0,3,4),false,(299473/500000)⟩⟩, .regular ⟨.polynomial 29,[53],⟨areaIndex (0,1,4),false,(272321/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(272321/1000000)⟩, ⟨areaIndex (0,3,4),false,(299473/500000)⟩, ⟨areaIndex (0,1,3),false,(151009/250000)⟩,
   ⟨areaIndex (3,5,9),true,(404719/1000000)⟩, ⟨areaIndex (3,4,9),true,(71757/200000)⟩, ⟨areaIndex (1,5,9),true,(238273/500000)⟩,
   ⟨areaIndex (1,4,9),true,(243847/500000)⟩, ⟨areaIndex (1,8,9),false,(129143/200000)⟩, ⟨areaIndex (1,4,7),true,(189783/500000)⟩,
   ⟨areaIndex (1,3,8),true,(344737/1000000)⟩, ⟨areaIndex (1,2,4),true,(367527/1000000)⟩, ⟨areaIndex (0,5,9),true,(175757/500000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 29,[38],⟨areaIndex (1,3,4),false,(439193/500000)⟩⟩, .regular ⟨.polynomial 78,[5],⟨areaIndex (4,5,9),false,(65169/125000)⟩⟩,
   .support 62 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [61, 72] ⟨areaIndex (0,1,9),true,(4153/40000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[5, 593, 608, 62, 5],⟨areaIndex (0,1,7),false,(104509/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[6, 594, 609, 63, 4, 5],⟨areaIndex (0,4,7),false,(228221/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,3, true⟩,[7, 595, 610, 64, 7],⟨areaIndex (1,3,7),false,(147991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[8, 596, 611, 65, 44, 5],⟨areaIndex (1,4,7),false,(294591/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[9, 597, 612, 66, 618, 557],⟨areaIndex (1,5,7),false,(13419/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[10, 598, 613, 67, 48, 47, 514],⟨areaIndex (2,5,7),false,(579339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[11, 599, 614, 68, 25, 63],⟨areaIndex (3,4,7),true,(173/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[12, 600, 615, 69, 24, 63],⟨areaIndex (3,5,7),true,(84883/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, true⟩,[13, 601, 616, 70, 33, 597, 26],⟨areaIndex (4,7,8),false,(256121/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(256121/1000000)⟩, ⟨areaIndex (3,5,7),true,(84883/500000)⟩, ⟨areaIndex (3,4,7),true,(173/1000)⟩,
   ⟨areaIndex (2,5,7),false,(579339/1000000)⟩, ⟨areaIndex (1,5,7),false,(13419/20000)⟩, ⟨areaIndex (1,4,7),false,(294591/500000)⟩,
   ⟨areaIndex (1,3,7),false,(147991/500000)⟩, ⟨areaIndex (0,4,7),false,(228221/500000)⟩, ⟨areaIndex (0,1,7),false,(104509/250000)⟩,
   ⟨areaIndex (0,1,9),true,(4153/40000)⟩, ⟨areaIndex (4,5,9),false,(65169/125000)⟩, ⟨areaIndex (1,3,4),false,(439193/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[14, 602, 617, 71, 23, 17, 520],⟨areaIndex (5,7,9),false,(26079/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, true⟩,[14, 74, 35, 617, 570, 569],⟨areaIndex (0,8,9),false,(559313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[15, 75, 36, 618, 15],⟨areaIndex (3,4,8),false,(102827/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,1, true⟩,[10, 75, 611, 37, 15, 11],⟨areaIndex (0,1,8),false,(135637/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,4, false⟩,[11, 76, 612, 38, 11],⟨areaIndex (0,4,8),false,(235613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[570, 595, 603, 47, 37, 81, 580],⟨areaIndex (7,8,9),true,(21483/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, false⟩,[17, 79, 604, 27, 567, 559],⟨areaIndex (3,8,9),false,(625509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,5,7, false⟩,[18, 80, 605, 28, 11, 8, 507],⟨areaIndex (5,7,8),false,(271361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[570, 46, 49, 29, 613, 600, 64],⟨areaIndex (2,8,9),true,(192127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[14, 81, 49, 607, 632, 623, 69],⟨areaIndex (0,5,8),true,(64959/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,1,7, true⟩,[15, 82, 50, 608, 15],⟨areaIndex (1,7,8),false,(368353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[15, 79, 51, 52, 77, 595, 13],⟨areaIndex (3,4,8),true,(208637/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(208637/1000000)⟩, ⟨areaIndex (1,7,8),false,(368353/1000000)⟩, ⟨areaIndex (0,5,8),true,(64959/500000)⟩,
   ⟨areaIndex (2,8,9),true,(192127/1000000)⟩, ⟨areaIndex (5,7,8),false,(271361/1000000)⟩, ⟨areaIndex (3,8,9),false,(625509/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(21483/200000)⟩, ⟨areaIndex (0,4,8),false,(235613/1000000)⟩, ⟨areaIndex (0,1,8),false,(135637/500000)⟩,
   ⟨areaIndex (3,4,8),false,(102827/250000)⟩, ⟨areaIndex (0,8,9),false,(559313/1000000)⟩, ⟨areaIndex (5,7,9),false,(26079/62500)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[571, 585, 49, 53, 32, 512, 587],⟨areaIndex (4,7,8),true,(6397/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[531, 14, 83, 607, 639, 76, 636],⟨areaIndex (0,1,7),true,(10769/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,7,9, false⟩,[17, 82, 83, 602, 568, 13],⟨areaIndex (7,8,9),false,(43457/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[568, 590, 595, 17, 79, 606, 71],⟨areaIndex (2,5,7),true,(180273/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[569, 591, 596, 18, 73, 606, 7],⟨areaIndex (2,7,8),true,(150287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[570, 592, 597, 19, 55, 594, 590],⟨areaIndex (5,7,8),true,(26027/250000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(26027/250000)⟩, ⟨areaIndex (2,7,8),true,(150287/1000000)⟩, ⟨areaIndex (2,5,7),true,(180273/500000)⟩,
   ⟨areaIndex (7,8,9),false,(43457/125000)⟩, ⟨areaIndex (0,1,7),true,(10769/50000)⟩, ⟨areaIndex (4,7,8),true,(6397/50000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(200527/500000)⟩, ⟨areaIndex (0,1,3),false,(151009/250000)⟩, ⟨areaIndex (0,1,4),true,(60807/500000)⟩,
   ⟨areaIndex (0,1,4),false,(272321/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(10769/50000)⟩,
   ⟨areaIndex (0,1,7),false,(104509/250000)⟩, ⟨areaIndex (0,1,8),false,(135637/500000)⟩, ⟨areaIndex (0,1,9),true,(4153/40000)⟩,
   ⟨areaIndex (0,1,9),false,(118728728583/200000000000)⟩, ⟨areaIndex (0,2,3),true,(8061/20000)⟩, ⟨areaIndex (0,2,3),false,(435396320721/500000000000)⟩,
   ⟨areaIndex (0,2,5),true,(36021/250000)⟩, ⟨areaIndex (0,2,8),true,(142243/1000000)⟩, ⟨areaIndex (0,3,4),true,(98991/250000)⟩,
   ⟨areaIndex (0,3,4),false,(299473/500000)⟩, ⟨areaIndex (0,3,5),true,(199373/500000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(86509/250000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(47319/500000)⟩, ⟨areaIndex (0,4,8),false,(235613/1000000)⟩, ⟨areaIndex (0,4,9),true,(378889/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,8),true,(64959/500000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(128661/1000000)⟩, ⟨areaIndex (0,8,9),false,(559313/1000000)⟩, ⟨areaIndex (1,2,3),true,(143269/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(367527/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,5),true,(85039/500000)⟩, ⟨areaIndex (1,2,8),true,(181527/1000000)⟩, ⟨areaIndex (1,2,9),false,(205318162191/500000000000)⟩,
   ⟨areaIndex (1,3,4),true,(727679/1000000)⟩, ⟨areaIndex (1,3,4),false,(439193/500000)⟩, ⟨areaIndex (1,3,5),true,(703889/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),false,(147991/500000)⟩,
   ⟨areaIndex (1,3,8),true,(344737/1000000)⟩, ⟨areaIndex (1,3,9),true,(82567/500000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(65879/500000)⟩, ⟨areaIndex (1,4,5),false,(252019/500000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(243847/500000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,5,8),true,(72221/500000)⟩,
   ⟨areaIndex (1,5,9),true,(238273/500000)⟩, ⟨areaIndex (1,5,9),false,(190048836889/200000000000)⟩, ⟨areaIndex (1,7,8),true,(158737/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(368353/1000000)⟩, ⟨areaIndex (1,8,9),false,(129143/200000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,3,5),true,(703889/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),false,(207323227293/500000000000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(180273/500000)⟩, ⟨areaIndex (2,5,7),false,(579339/1000000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(377719/1000000)⟩, ⟨areaIndex (2,5,9),false,(388615608361/500000000000)⟩, ⟨areaIndex (2,7,8),true,(150287/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(192127/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(173/1000)⟩,
   ⟨areaIndex (3,4,8),true,(208637/1000000)⟩, ⟨areaIndex (3,4,8),false,(102827/250000)⟩, ⟨areaIndex (3,4,9),true,(71757/200000)⟩,
   ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,5,9),true,(404719/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),false,(625509/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(166527/1000000)⟩, ⟨areaIndex (4,5,9),false,(65169/125000)⟩, ⟨areaIndex (4,7,8),true,(6397/50000)⟩,
   ⟨areaIndex (4,7,8),false,(256121/1000000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(15559/100000)⟩,
   ⟨areaIndex (5,7,8),true,(26027/250000)⟩, ⟨areaIndex (5,7,8),false,(271361/1000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (7,8,9),true,(21483/200000)⟩, ⟨areaIndex (7,8,9),false,(43457/125000)⟩]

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
  have hsub : exported.all (state47.contains) = true := by decide +kernel
  intro e he
  exact hb48 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpmmpStage2
