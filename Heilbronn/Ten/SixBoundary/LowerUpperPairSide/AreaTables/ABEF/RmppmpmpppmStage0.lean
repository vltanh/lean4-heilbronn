module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmpmpppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmpppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(170229/250000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((438947/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(351531/500000)), ((212863/1000000),(88357/125000)), ((45827/200000),(907/1000)), ((89287/250000),(442847/500000)), ((71/100),(1)), ((119863/1000000),(593303/1000000))]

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
   Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(212177179/250000000)⟩, ⟨areaIndex (2,4,9),false,(157199911083/200000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(162080991/250000000)⟩,
   ⟨areaIndex (0,2,8),false,(399059193453/500000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(220056613617/250000000000)⟩, ⟨areaIndex (0,1,9),false,(134331148793/200000000000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(4928086347/6250000000)⟩, ⟨areaIndex (0,1,3),false,(203568307497/250000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (212177179/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (157199911083/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (123580509/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (162080991/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (399059193453/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (220056613617/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (134331148793/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (519154970409/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (4928086347/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (203568307497/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (0,4,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (0,4,9) 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .fan (2,4,9) 8

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨0,3,4,7,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 3 1 4 5 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 4 2 3 5 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 7 0 2 4 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 5 1 3 4 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 4 7 1 2 3 5

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,1,3,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,1,4,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,2,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,2,4,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,3,4,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,3,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,4,8,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,4,8,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,3,4,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,4,5,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,4,8,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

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

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (0,1,4) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,2,4) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,2,8) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,3,4) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,3,4) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,4,9) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (2,5,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 4 7 0 1 2 9

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (1,4,5,7)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,4,5) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 2 4 3 5 7 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (3,5,7,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (1,4,5) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (2,3,4) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (2,3,5) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (0,1,8) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (0,2,3) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (2,5,7,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 28],⟨areaIndex (0,7,8),false,(280287/1000000)⟩⟩, .regular ⟨.polynomial 1,[14, 65, 35],⟨areaIndex (0,5,8),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[14, 67, 60],⟨areaIndex (3,7,9),false,(601137/1000000)⟩⟩, .regular ⟨.polynomial 3,[14, 61, 30],⟨areaIndex (0,4,7),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[15, 61, 30],⟨areaIndex (0,4,8),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 5,[6, 48, 31],⟨areaIndex (2,8,9),false,(3/5)⟩⟩,
   .regular ⟨.polynomial 6,[84, 68, 83, 74, 23],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 7,[74, 65, 72, 69, 19],⟨areaIndex (0,4,7),true,(114959/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[81, 42, 72, 53, 21],⟨areaIndex (2,3,8),true,(25703/250000)⟩⟩, .regular ⟨.polynomial 9,[65, 42, 58, 53, 13],⟨areaIndex (1,3,9),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[82, 36, 72, 53, 11],⟨areaIndex (0,4,8),true,(57563/500000)⟩⟩, .regular ⟨.polynomial 11,[65, 46, 60, 52, 15],⟨areaIndex (1,5,7),true,(93731/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(93731/1000000)⟩, ⟨areaIndex (0,4,8),true,(57563/500000)⟩, ⟨areaIndex (1,3,9),true,(93731/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(25703/250000)⟩, ⟨areaIndex (0,4,7),true,(114959/1000000)⟩, ⟨areaIndex (0,1,9),true,(25661/250000)⟩,
   ⟨areaIndex (2,8,9),false,(3/5)⟩, ⟨areaIndex (0,4,8),false,(508137/1000000)⟩, ⟨areaIndex (0,4,7),false,(508137/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(601137/1000000)⟩, ⟨areaIndex (0,5,8),false,(694137/1000000)⟩, ⟨areaIndex (0,7,8),false,(280287/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[77, 39, 70, 50, 8],⟨areaIndex (3,7,9),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 13,[87, 39, 70, 59, 8],⟨areaIndex (1,8,9),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 14,[83, 40, 71, 57, 9],⟨areaIndex (2,8,9),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 15,[8, 57, 77, 66, 20],⟨areaIndex (0,2,9),true,(1628/15625)⟩⟩,
   .regular ⟨.polynomial 16,[64, 81, 4, 83, 63, 82, 38],⟨areaIndex (4,5,7),true,(47923/500000)⟩⟩, .regular ⟨.polynomial 17,[62, 64, 52, 72, 58, 67, 23],⟨areaIndex (2,3,7),true,(33019/250000)⟩⟩,
   .regular ⟨.polynomial 18,[60, 93, 80, 71, 2, 65, 35],⟨areaIndex (1,7,9),true,(22727/200000)⟩⟩, .regular ⟨.polynomial 19,[69, 60, 57, 73, 66, 64, 21],⟨areaIndex (1,3,7),true,(33019/250000)⟩⟩,
   .regular ⟨.polynomial 20,[76, 3, 65, 67, 74, 58, 27],⟨areaIndex (2,4,7),true,(100389/1000000)⟩⟩, .regular ⟨.polynomial 21,[96, 86, 1],⟨areaIndex (0,1,3),true,(79519/250000)⟩⟩,
   .regular ⟨.polynomial 22,[97, 14, 69],⟨areaIndex (0,1,4),true,(300959/1000000)⟩⟩, .regular ⟨.polynomial 23,[93, 88, 5],⟨areaIndex (0,2,3),true,(79519/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(79519/250000)⟩, ⟨areaIndex (0,1,4),true,(300959/1000000)⟩, ⟨areaIndex (0,1,3),true,(79519/250000)⟩,
   ⟨areaIndex (2,4,7),true,(100389/1000000)⟩, ⟨areaIndex (1,3,7),true,(33019/250000)⟩, ⟨areaIndex (1,7,9),true,(22727/200000)⟩,
   ⟨areaIndex (2,3,7),true,(33019/250000)⟩, ⟨areaIndex (4,5,7),true,(47923/500000)⟩, ⟨areaIndex (0,2,9),true,(1628/15625)⟩,
   ⟨areaIndex (2,8,9),true,(51063/500000)⟩, ⟨areaIndex (1,8,9),true,(51063/500000)⟩, ⟨areaIndex (3,7,9),true,(51063/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[94, 16, 3],⟨areaIndex (0,2,4),true,(77087/250000)⟩⟩, .regular ⟨.polynomial 25,[89, 14, 62],⟨areaIndex (0,3,4),true,(150563/500000)⟩⟩,
   .regular ⟨.polynomial 26,[91, 84, 13],⟨areaIndex (0,3,9),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 27,[16, 38, 53],⟨areaIndex (0,8,9),false,(672011/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[74, 14, 54],⟨areaIndex (1,4,9),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 29,[20, 72, 66],⟨areaIndex (2,3,4),true,(72203/250000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 71, 13],⟨areaIndex (2,4,5),true,(57847/200000)⟩⟩, .regular ⟨.polynomial 31,[74, 16, 57],⟨areaIndex (2,4,9),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 32,[71],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 32,[78],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 33,[4],⟨areaIndex (2,4,5),false,(177797/250000)⟩⟩, .regular ⟨.polynomial 33,[4],⟨areaIndex (2,3,4),false,(142153/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(142153/200000)⟩, ⟨areaIndex (2,4,5),false,(177797/250000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,4,9),true,(144063/500000)⟩, ⟨areaIndex (2,4,5),true,(57847/200000)⟩,
   ⟨areaIndex (2,3,4),true,(72203/250000)⟩, ⟨areaIndex (1,4,9),true,(144063/500000)⟩, ⟨areaIndex (0,8,9),false,(672011/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(144063/500000)⟩, ⟨areaIndex (0,3,4),true,(150563/500000)⟩, ⟨areaIndex (0,2,4),true,(77087/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[57, 83, 28, 111, 105, 88, 79],⟨areaIndex (2,7,8),true,(57469/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[52, 0, 96, 107, 10, 81, 68],⟨areaIndex (3,7,9),true,(1211/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[51, 72, 98, 102, 16, 87],⟨areaIndex (1,3,8),true,(106941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[52, 73, 99, 103, 15, 84],⟨areaIndex (2,3,8),true,(106941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[53, 74, 100, 104, 111, 7],⟨areaIndex (2,5,8),false,(705497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,4, true⟩,[53, 3, 99, 106, 15, 103],⟨areaIndex (0,4,7),true,(117573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,9, false⟩,[54, 4, 100, 107, 53, 78],⟨areaIndex (4,7,9),false,(330587/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[54, 69, 100, 32, 64, 62],⟨areaIndex (0,1,8),false,(137979/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[16, 67, 102, 103, 107, 74, 73],⟨areaIndex (4,5,7),true,(5937/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[53, 82, 91, 6, 96, 89, 13],⟨areaIndex (2,8,9),true,(116333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[52, 1, 34, 93, 102, 16, 91],⟨areaIndex (2,3,7),true,(8861/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[53, 2, 35, 94, 98, 15, 87],⟨areaIndex (2,7,9),true,(133367/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(133367/1000000)⟩, ⟨areaIndex (2,3,7),true,(8861/50000)⟩, ⟨areaIndex (2,8,9),true,(116333/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(5937/50000)⟩, ⟨areaIndex (0,1,8),false,(137979/200000)⟩, ⟨areaIndex (4,7,9),false,(330587/500000)⟩,
   ⟨areaIndex (0,4,7),true,(117573/1000000)⟩, ⟨areaIndex (2,5,8),false,(705497/1000000)⟩, ⟨areaIndex (2,3,8),true,(106941/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(106941/1000000)⟩, ⟨areaIndex (3,7,9),true,(1211/10000)⟩, ⟨areaIndex (2,7,8),true,(57469/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[12, 85, 91, 8, 101, 28, 95],⟨areaIndex (1,7,8),true,(1533/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[16, 84, 90, 2, 19, 14],⟨areaIndex (2,4,7),false,(194943/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[17, 85, 91, 3, 14, 16],⟨areaIndex (3,4,7),false,(558799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[18, 86, 92, 4, 18],⟨areaIndex (3,5,7),false,(31839/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[17, 7, 93, 31, 130, 29, 128],⟨areaIndex (0,1,7),true,(60097/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[54, 79, 7, 96, 70, 67],⟨areaIndex (0,2,8),false,(74967/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[55, 80, 8, 97, 29, 116],⟨areaIndex (0,4,8),true,(59299/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[14, 80, 18, 96, 99, 88, 86],⟨areaIndex (3,7,9),true,(61651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[5, 84, 88, 93, 122, 119, 117],⟨areaIndex (0,5,8),true,(24791/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[6, 85, 89, 94, 47, 28, 38],⟨areaIndex (1,8,9),true,(32349/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[7, 86, 90, 95, 102, 26, 10],⟨areaIndex (2,8,9),true,(4131/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[7, 84, 91, 93, 108, 39],⟨areaIndex (1,3,8),true,(60323/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(60323/500000)⟩, ⟨areaIndex (2,8,9),true,(4131/31250)⟩, ⟨areaIndex (1,8,9),true,(32349/250000)⟩,
   ⟨areaIndex (0,5,8),true,(24791/200000)⟩, ⟨areaIndex (3,7,9),true,(61651/500000)⟩, ⟨areaIndex (0,4,8),true,(59299/500000)⟩,
   ⟨areaIndex (0,2,8),false,(74967/100000)⟩, ⟨areaIndex (0,1,7),true,(60097/500000)⟩, ⟨areaIndex (3,5,7),false,(31839/50000)⟩,
   ⟨areaIndex (3,4,7),false,(558799/1000000)⟩, ⟨areaIndex (2,4,7),false,(194943/500000)⟩, ⟨areaIndex (1,7,8),true,(1533/15625)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[11, 92],⟨areaIndex (1,3,5),true,(348981/500000)⟩⟩, .regular ⟨.polynomial 35,[24, 93],⟨areaIndex (2,3,5),true,(178697/250000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 20, 109],⟨areaIndex (0,1,4),true,(330767/1000000)⟩⟩, .regular ⟨.polynomial 37,[133, 21, 42],⟨areaIndex (0,2,4),true,(155481/500000)⟩⟩,
   .regular ⟨.polynomial 38,[134, 123, 27],⟨areaIndex (0,2,8),true,(150469/500000)⟩⟩, .regular ⟨.polynomial 39,[129, 10, 102],⟨areaIndex (0,3,4),true,(152299/500000)⟩⟩,
   .regular ⟨.polynomial 1,[130, 9, 100],⟨areaIndex (0,3,5),true,(61991/200000)⟩⟩, .regular ⟨.polynomial 2,[132, 125, 11],⟨areaIndex (0,3,9),true,(154651/500000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 114, 105],⟨areaIndex (1,3,4),true,(153323/500000)⟩⟩, .regular ⟨.polynomial 41,[115, 11, 95],⟨areaIndex (1,4,9),true,(78849/250000)⟩⟩,
   .regular ⟨.polynomial 5,[113, 11, 96],⟨areaIndex (2,4,9),true,(19887/62500)⟩⟩, .regular ⟨.polynomial 42,[112, 23, 95],⟨areaIndex (2,5,9),true,(319367/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(319367/1000000)⟩, ⟨areaIndex (2,4,9),true,(19887/62500)⟩, ⟨areaIndex (1,4,9),true,(78849/250000)⟩,
   ⟨areaIndex (1,3,4),true,(153323/500000)⟩, ⟨areaIndex (0,3,9),true,(154651/500000)⟩, ⟨areaIndex (0,3,5),true,(61991/200000)⟩,
   ⟨areaIndex (0,3,4),true,(152299/500000)⟩, ⟨areaIndex (0,2,8),true,(150469/500000)⟩, ⟨areaIndex (0,2,4),true,(155481/500000)⟩,
   ⟨areaIndex (0,1,4),true,(330767/1000000)⟩, ⟨areaIndex (2,3,5),true,(178697/250000)⟩, ⟨areaIndex (1,3,5),true,(348981/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 6,[150, 134, 9, 56, 89],⟨areaIndex (0,1,9),true,(7019/62500)⟩⟩, .regular ⟨.polynomial 7,[7, 131, 138, 135, 85],⟨areaIndex (0,4,7),true,(3687/31250)⟩⟩,
   .regular ⟨.polynomial 9,[130, 107, 13, 118, 41],⟨areaIndex (1,3,9),true,(100173/1000000)⟩⟩, .regular ⟨.polynomial 43,[13, 107, 28, 109, 23],⟨areaIndex (2,3,8),true,(5211/40000)⟩⟩,
   .regular ⟨.polynomial 10,[12, 102, 138, 119, 77],⟨areaIndex (0,4,8),true,(118907/1000000)⟩⟩, .regular ⟨.polynomial 11,[131, 112, 16, 118, 44],⟨areaIndex (1,5,7),true,(100173/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[5, 7, 140, 129, 83],⟨areaIndex (0,2,9),true,(112127/1000000)⟩⟩, .regular ⟨.polynomial 18,[8, 26, 141, 132, 0, 126, 96],⟨areaIndex (1,7,9),true,(64211/500000)⟩⟩,
   .regular ⟨.polynomial 19,[11, 121, 118, 134, 127, 18, 45],⟨areaIndex (1,3,7),true,(170053/1000000)⟩⟩, .regular ⟨.polynomial 44,[159, 108, 132, 7, 2, 128, 31],⟨areaIndex (0,1,9),true,(60719/500000)⟩⟩,
   .regular ⟨.polynomial 20,[138, 37, 20, 129, 136, 120, 89],⟨areaIndex (2,4,7),true,(26123/250000)⟩⟩, .regular ⟨.polynomial 22,[30, 9, 130],⟨areaIndex (0,1,4),true,(165589/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(165589/500000)⟩, ⟨areaIndex (2,4,7),true,(26123/250000)⟩, ⟨areaIndex (0,1,9),true,(60719/500000)⟩,
   ⟨areaIndex (1,3,7),true,(170053/1000000)⟩, ⟨areaIndex (1,7,9),true,(64211/500000)⟩, ⟨areaIndex (0,2,9),true,(112127/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(100173/1000000)⟩, ⟨areaIndex (0,4,8),true,(118907/1000000)⟩, ⟨areaIndex (2,3,8),true,(5211/40000)⟩,
   ⟨areaIndex (1,3,9),true,(100173/1000000)⟩, ⟨areaIndex (0,4,7),true,(3687/31250)⟩, ⟨areaIndex (0,1,9),true,(7019/62500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 24,[154, 10, 1],⟨areaIndex (0,2,4),true,(78869/250000)⟩⟩, .regular ⟨.polynomial 25,[149, 8, 122],⟨areaIndex (0,3,4),true,(304907/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[133, 8, 41],⟨areaIndex (1,4,5),true,(311913/1000000)⟩⟩, .regular ⟨.polynomial 29,[11, 130, 124],⟨areaIndex (2,3,4),true,(12651/40000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 129, 43],⟨areaIndex (2,4,5),true,(39529/125000)⟩⟩, .regular ⟨.polynomial 32,[27],⟨areaIndex (3,4,5),false,(71303/250000)⟩⟩,
   .regular ⟨.polynomial 33,[2],⟨areaIndex (2,4,5),false,(27349/40000)⟩⟩, .regular ⟨.polynomial 33,[2],⟨areaIndex (2,3,4),false,(85471/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[113, 139, 18, 39, 27, 144, 135],⟨areaIndex (2,7,8),true,(4701/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[49, 44, 152, 40, 156, 6, 123],⟨areaIndex (4,5,7),true,(12251/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[40, 1, 153, 164, 26, 138, 125],⟨areaIndex (3,7,9),true,(126909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,4, true⟩,[107, 0, 153, 160, 9, 157],⟨areaIndex (0,4,7),true,(5901/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(5901/50000)⟩, ⟨areaIndex (3,7,9),true,(126909/1000000)⟩, ⟨areaIndex (4,5,7),true,(12251/100000)⟩,
   ⟨areaIndex (2,7,8),true,(4701/40000)⟩, ⟨areaIndex (2,3,4),false,(85471/125000)⟩, ⟨areaIndex (2,4,5),false,(27349/40000)⟩,
   ⟨areaIndex (3,4,5),false,(71303/250000)⟩, ⟨areaIndex (2,4,5),true,(39529/125000)⟩, ⟨areaIndex (2,3,4),true,(12651/40000)⟩,
   ⟨areaIndex (1,4,5),true,(311913/1000000)⟩, ⟨areaIndex (0,3,4),true,(304907/1000000)⟩, ⟨areaIndex (0,2,4),true,(78869/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[107, 122, 153, 19, 117, 115],⟨areaIndex (0,1,8),false,(689393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[103, 3, 19, 144, 153, 9, 35],⟨areaIndex (2,3,7),true,(45991/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[104, 4, 20, 145, 149, 27, 26],⟨areaIndex (2,7,9),true,(35617/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 136, 142, 23, 152, 18, 146],⟨areaIndex (1,7,8),true,(2587/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[67, 135, 141, 2, 12, 9],⟨areaIndex (2,4,7),false,(370871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[68, 136, 142, 3, 68],⟨areaIndex (3,5,7),false,(157509/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[11, 8, 143, 19, 180, 18, 178],⟨areaIndex (0,1,7),true,(31349/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 9, 144, 20, 11, 13],⟨areaIndex (3,4,7),false,(132463/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[105, 130, 45, 147, 19, 166],⟨areaIndex (0,4,8),true,(119441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 133, 137, 142, 38, 168, 166],⟨areaIndex (0,5,8),true,(3277/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 134, 138, 143, 31, 36, 26],⟨areaIndex (1,8,9),true,(142907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 135, 139, 144, 151, 36, 8],⟨areaIndex (2,8,9),true,(17651/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(17651/125000)⟩, ⟨areaIndex (1,8,9),true,(142907/1000000)⟩, ⟨areaIndex (0,5,8),true,(3277/25000)⟩,
   ⟨areaIndex (0,4,8),true,(119441/1000000)⟩, ⟨areaIndex (3,4,7),false,(132463/250000)⟩, ⟨areaIndex (0,1,7),true,(31349/250000)⟩,
   ⟨areaIndex (3,5,7),false,(157509/250000)⟩, ⟨areaIndex (2,4,7),false,(370871/1000000)⟩, ⟨areaIndex (1,7,8),true,(2587/25000)⟩,
   ⟨areaIndex (2,7,9),true,(35617/250000)⟩, ⟨areaIndex (2,3,7),true,(45991/250000)⟩, ⟨areaIndex (0,1,8),false,(689393/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[6, 133, 140, 142, 47, 27],⟨areaIndex (1,3,8),true,(2002/15625)⟩⟩, .regular ⟨.polynomial 34,[9, 141],⟨areaIndex (1,3,5),true,(70333/100000)⟩⟩,
   .regular ⟨.polynomial 35,[17, 142],⟨areaIndex (2,3,5),true,(5739/8000)⟩⟩, .regular ⟨.polynomial 37,[181, 15, 28],⟨areaIndex (0,2,4),true,(39439/125000)⟩⟩,
   .regular ⟨.polynomial 38,[182, 171, 19],⟨areaIndex (0,2,8),true,(12141/40000)⟩⟩, .regular ⟨.polynomial 39,[177, 8, 150],⟨areaIndex (0,3,4),true,(305441/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[178, 8, 148],⟨areaIndex (0,3,5),true,(7927/25000)⟩⟩, .regular ⟨.polynomial 2,[180, 173, 20],⟨areaIndex (0,3,9),true,(312909/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 162, 153],⟨areaIndex (1,3,4),true,(19633/62500)⟩⟩, .regular ⟨.polynomial 41,[163, 10, 143],⟨areaIndex (1,4,9),true,(328907/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[35, 159, 24],⟨areaIndex (2,4,5),true,(160001/500000)⟩⟩, .regular ⟨.polynomial 5,[162, 11, 145],⟨areaIndex (2,4,9),true,(40901/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(40901/125000)⟩, ⟨areaIndex (2,4,5),true,(160001/500000)⟩, ⟨areaIndex (1,4,9),true,(328907/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(19633/62500)⟩, ⟨areaIndex (0,3,9),true,(312909/1000000)⟩, ⟨areaIndex (0,3,5),true,(7927/25000)⟩,
   ⟨areaIndex (0,3,4),true,(305441/1000000)⟩, ⟨areaIndex (0,2,8),true,(12141/40000)⟩, ⟨areaIndex (0,2,4),true,(39439/125000)⟩,
   ⟨areaIndex (2,3,5),true,(5739/8000)⟩, ⟨areaIndex (1,3,5),true,(70333/100000)⟩, ⟨areaIndex (1,3,8),true,(2002/15625)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 42,[161, 21, 144],⟨areaIndex (2,5,9),true,(82117/250000)⟩⟩, .regular ⟨.polynomial 7,[7, 179, 186, 183, 133],⟨areaIndex (0,4,7),true,(118083/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[178, 155, 12, 166, 89],⟨areaIndex (1,3,9),true,(25181/250000)⟩⟩, .regular ⟨.polynomial 43,[12, 155, 25, 157, 21],⟨areaIndex (2,3,8),true,(133047/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[12, 150, 186, 167, 125],⟨areaIndex (0,4,8),true,(59723/500000)⟩⟩, .regular ⟨.polynomial 11,[179, 160, 15, 166, 92],⟨areaIndex (1,5,7),true,(25181/250000)⟩⟩,
   .regular ⟨.polynomial 15,[44, 6, 188, 177, 131],⟨areaIndex (0,2,9),true,(116601/1000000)⟩⟩, .regular ⟨.polynomial 18,[7, 24, 189, 180, 0, 174, 144],⟨areaIndex (1,7,9),true,(66027/500000)⟩⟩,
   .regular ⟨.polynomial 47,[163, 171, 160, 9, 162, 45, 36],⟨areaIndex (5,7,8),true,(47841/500000)⟩⟩, .regular ⟨.polynomial 19,[12, 170, 167, 183, 176, 18, 38],⟨areaIndex (1,3,7),true,(89127/500000)⟩⟩,
   .regular ⟨.polynomial 44,[208, 157, 181, 8, 3, 177, 29],⟨areaIndex (0,1,9),true,(128811/1000000)⟩⟩, .regular ⟨.polynomial 20,[187, 37, 20, 178, 185, 169, 138],⟨areaIndex (2,4,7),true,(105089/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(105089/1000000)⟩, ⟨areaIndex (0,1,9),true,(128811/1000000)⟩, ⟨areaIndex (1,3,7),true,(89127/500000)⟩,
   ⟨areaIndex (5,7,8),true,(47841/500000)⟩, ⟨areaIndex (1,7,9),true,(66027/500000)⟩, ⟨areaIndex (0,2,9),true,(116601/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(25181/250000)⟩, ⟨areaIndex (0,4,8),true,(59723/500000)⟩, ⟨areaIndex (2,3,8),true,(133047/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(25181/250000)⟩, ⟨areaIndex (0,4,7),true,(118083/1000000)⟩, ⟨areaIndex (2,5,9),true,(82117/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 22,[29, 10, 179],⟨areaIndex (0,1,4),true,(336479/1000000)⟩⟩, .regular ⟨.polynomial 24,[203, 11, 1],⟨areaIndex (0,2,4),true,(79043/250000)⟩⟩,
   .regular ⟨.polynomial 45,[181, 8, 40],⟨areaIndex (1,4,5),true,(158117/500000)⟩⟩, .regular ⟨.polynomial 29,[11, 178, 172],⟨areaIndex (2,3,4),true,(319047/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 177, 42],⟨areaIndex (2,4,5),true,(320599/1000000)⟩⟩, .regular ⟨.polynomial 48,[171, 169, 8],⟨areaIndex (3,5,7),true,(140841/500000)⟩⟩,
   .regular ⟨.polynomial 32,[27],⟨areaIndex (3,4,5),false,(2261/8000)⟩⟩, .regular ⟨.polynomial 33,[3],⟨areaIndex (2,4,5),false,(680953/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[3],⟨areaIndex (2,3,4),false,(679401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[162, 188, 19, 38, 28, 193, 184],⟨areaIndex (2,7,8),true,(11783/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[45, 42, 201, 39, 205, 7, 172],⟨areaIndex (4,5,7),true,(61557/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[89, 1, 202, 213, 27, 187, 174],⟨areaIndex (3,7,9),true,(31891/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(31891/250000)⟩, ⟨areaIndex (4,5,7),true,(61557/500000)⟩, ⟨areaIndex (2,7,8),true,(11783/100000)⟩,
   ⟨areaIndex (2,3,4),false,(679401/1000000)⟩, ⟨areaIndex (2,4,5),false,(680953/1000000)⟩, ⟨areaIndex (3,4,5),false,(2261/8000)⟩,
   ⟨areaIndex (3,5,7),true,(140841/500000)⟩, ⟨areaIndex (2,4,5),true,(320599/1000000)⟩, ⟨areaIndex (2,3,4),true,(319047/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(158117/500000)⟩, ⟨areaIndex (0,2,4),true,(79043/250000)⟩, ⟨areaIndex (0,1,4),true,(336479/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[155, 170, 201, 19, 165, 163],⟨areaIndex (0,1,8),false,(689321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[151, 2, 19, 192, 201, 9, 34],⟨areaIndex (2,3,7),true,(184693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[152, 3, 20, 193, 197, 26, 25],⟨areaIndex (2,7,9),true,(144599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 184, 190, 23, 200, 17, 194],⟨areaIndex (1,7,8),true,(10467/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[115, 10, 189, 2, 12, 8],⟨areaIndex (2,4,7),false,(183469/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[116, 11, 190, 3, 116],⟨areaIndex (3,5,7),false,(629307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[10, 7, 191, 18, 228, 17, 226],⟨areaIndex (0,1,7),true,(31563/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 8, 192, 19, 10, 12],⟨areaIndex (3,4,7),false,(26269/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[153, 178, 44, 195, 18, 214],⟨areaIndex (0,4,8),true,(29881/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 181, 185, 190, 38, 216, 214],⟨areaIndex (0,5,8),true,(26533/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 182, 186, 191, 31, 36, 26],⟨areaIndex (1,8,9),true,(146661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 183, 187, 192, 199, 35, 8],⟨areaIndex (2,8,9),true,(17949/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(17949/125000)⟩, ⟨areaIndex (1,8,9),true,(146661/1000000)⟩, ⟨areaIndex (0,5,8),true,(26533/200000)⟩,
   ⟨areaIndex (0,4,8),true,(29881/250000)⟩, ⟨areaIndex (3,4,7),false,(26269/50000)⟩, ⟨areaIndex (0,1,7),true,(31563/250000)⟩,
   ⟨areaIndex (3,5,7),false,(629307/1000000)⟩, ⟨areaIndex (2,4,7),false,(183469/500000)⟩, ⟨areaIndex (1,7,8),true,(10467/100000)⟩,
   ⟨areaIndex (2,7,9),true,(144599/1000000)⟩, ⟨areaIndex (2,3,7),true,(184693/1000000)⟩, ⟨areaIndex (0,1,8),false,(689321/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[6, 27, 188, 190, 46, 26],⟨areaIndex (1,3,8),true,(130281/1000000)⟩⟩, .regular ⟨.polynomial 34,[9, 189],⟨areaIndex (1,3,5),true,(17613/25000)⟩⟩,
   .regular ⟨.polynomial 35,[16, 190],⟨areaIndex (2,3,5),true,(8971/12500)⟩⟩, .regular ⟨.polynomial 38,[229, 218, 17],⟨areaIndex (0,2,8),true,(30383/100000)⟩⟩,
   .regular ⟨.polynomial 39,[224, 7, 197],⟨areaIndex (0,3,4),true,(76381/250000)⟩⟩, .regular ⟨.polynomial 1,[225, 7, 195],⟨areaIndex (0,3,5),true,(63733/200000)⟩⟩,
   .regular ⟨.polynomial 2,[227, 220, 18],⟨areaIndex (0,3,9),true,(78391/250000)⟩⟩, .regular ⟨.polynomial 40,[6, 209, 200],⟨areaIndex (1,3,4),true,(316281/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[210, 9, 190],⟨areaIndex (1,4,9),true,(332661/1000000)⟩⟩, .regular ⟨.polynomial 46,[33, 206, 22],⟨areaIndex (2,4,5),true,(321203/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[209, 10, 192],⟨areaIndex (2,4,9),true,(41199/125000)⟩⟩, .regular ⟨.polynomial 42,[208, 20, 191],⟨areaIndex (2,5,9),true,(330599/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(330599/1000000)⟩, ⟨areaIndex (2,4,9),true,(41199/125000)⟩, ⟨areaIndex (2,4,5),true,(321203/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(332661/1000000)⟩, ⟨areaIndex (1,3,4),true,(316281/1000000)⟩, ⟨areaIndex (0,3,9),true,(78391/250000)⟩,
   ⟨areaIndex (0,3,5),true,(63733/200000)⟩, ⟨areaIndex (0,3,4),true,(76381/250000)⟩, ⟨areaIndex (0,2,8),true,(30383/100000)⟩,
   ⟨areaIndex (2,3,5),true,(8971/12500)⟩, ⟨areaIndex (1,3,5),true,(17613/25000)⟩, ⟨areaIndex (1,3,8),true,(130281/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 7,[7, 226, 233, 230, 180],⟨areaIndex (0,4,7),true,(118093/1000000)⟩⟩, .regular ⟨.polynomial 9,[225, 202, 11, 213, 136],⟨areaIndex (1,3,9),true,(50423/500000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 202, 24, 204, 20],⟨areaIndex (2,3,8),true,(66677/500000)⟩⟩, .regular ⟨.polynomial 11,[225, 33, 13, 212, 138],⟨areaIndex (1,5,7),true,(101121/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[41, 5, 234, 223, 177],⟨areaIndex (0,2,9),true,(59821/500000)⟩⟩, .regular ⟨.polynomial 18,[6, 22, 235, 226, 0, 220, 190],⟨areaIndex (1,7,9),true,(66517/500000)⟩⟩,
   .regular ⟨.polynomial 47,[36, 217, 206, 8, 208, 42, 33],⟨areaIndex (5,7,8),true,(96911/1000000)⟩⟩, .regular ⟨.polynomial 19,[11, 216, 213, 229, 222, 16, 35],⟨areaIndex (1,3,7),true,(35863/200000)⟩⟩,
   .regular ⟨.polynomial 44,[254, 203, 227, 7, 3, 223, 27],⟨areaIndex (0,1,9),true,(26193/200000)⟩⟩, .regular ⟨.polynomial 20,[233, 34, 18, 224, 231, 215, 184],⟨areaIndex (2,4,7),true,(52587/500000)⟩⟩,
   .regular ⟨.polynomial 22,[27, 9, 225],⟨areaIndex (0,1,4),true,(67469/200000)⟩⟩, .regular ⟨.polynomial 24,[249, 10, 1],⟨areaIndex (0,2,4),true,(316267/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(316267/1000000)⟩, ⟨areaIndex (0,1,4),true,(67469/200000)⟩, ⟨areaIndex (2,4,7),true,(52587/500000)⟩,
   ⟨areaIndex (0,1,9),true,(26193/200000)⟩, ⟨areaIndex (1,3,7),true,(35863/200000)⟩, ⟨areaIndex (5,7,8),true,(96911/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(66517/500000)⟩, ⟨areaIndex (0,2,9),true,(59821/500000)⟩, ⟨areaIndex (1,5,7),true,(101121/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(66677/500000)⟩, ⟨areaIndex (1,3,9),true,(50423/500000)⟩, ⟨areaIndex (0,4,7),true,(118093/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 45,[227, 8, 37],⟨areaIndex (1,4,5),true,(63447/200000)⟩⟩, .regular ⟨.polynomial 29,[10, 224, 218],⟨areaIndex (2,3,4),true,(159677/500000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 223, 39],⟨areaIndex (2,4,5),true,(40161/125000)⟩⟩, .regular ⟨.polynomial 48,[217, 215, 8],⟨areaIndex (3,5,7),true,(282911/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[25],⟨areaIndex (3,4,5),false,(3529/12500)⟩⟩, .regular ⟨.polynomial 33,[3],⟨areaIndex (2,4,5),false,(340323/500000)⟩⟩,
   .regular ⟨.polynomial 33,[3],⟨areaIndex (2,3,4),false,(84839/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[208, 234, 18, 36, 27, 239, 230],⟨areaIndex (2,7,8),true,(58933/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[43, 40, 247, 37, 251, 7, 218],⟨areaIndex (4,5,7),true,(30813/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[135, 1, 248, 259, 26, 233, 220],⟨areaIndex (3,7,9),true,(127677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[201, 216, 247, 37, 211, 209],⟨areaIndex (0,1,8),false,(689311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[197, 2, 19, 238, 247, 9, 32],⟨areaIndex (2,3,7),true,(184863/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(184863/1000000)⟩, ⟨areaIndex (0,1,8),false,(689311/1000000)⟩, ⟨areaIndex (3,7,9),true,(127677/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(30813/250000)⟩, ⟨areaIndex (2,7,8),true,(58933/500000)⟩, ⟨areaIndex (2,3,4),false,(84839/125000)⟩,
   ⟨areaIndex (2,4,5),false,(340323/500000)⟩, ⟨areaIndex (3,4,5),false,(3529/12500)⟩, ⟨areaIndex (3,5,7),true,(282911/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(40161/125000)⟩, ⟨areaIndex (2,3,4),true,(159677/500000)⟩, ⟨areaIndex (1,4,5),true,(63447/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[198, 3, 20, 239, 243, 25, 24],⟨areaIndex (2,7,9),true,(145203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 230, 236, 22, 246, 17, 240],⟨areaIndex (1,7,8),true,(104827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[161, 10, 235, 2, 12, 8],⟨areaIndex (2,4,7),false,(91451/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[162, 11, 236, 3, 162],⟨areaIndex (3,5,7),false,(629137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[10, 7, 237, 18, 274, 17, 272],⟨areaIndex (0,1,7),true,(63193/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 8, 238, 19, 10, 12],⟨areaIndex (3,4,7),false,(262363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[199, 224, 42, 241, 18, 260],⟨areaIndex (0,4,8),true,(23907/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 227, 231, 236, 37, 262, 260],⟨areaIndex (0,5,8),true,(26599/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 228, 232, 237, 30, 35, 26],⟨areaIndex (1,8,9),true,(36909/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 229, 233, 238, 245, 34, 8],⟨areaIndex (2,8,9),true,(18023/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[6, 27, 234, 236, 44, 26],⟨areaIndex (1,3,8),true,(130649/1000000)⟩⟩, .regular ⟨.polynomial 34,[9, 235],⟨areaIndex (1,3,5),true,(704677/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(704677/1000000)⟩, ⟨areaIndex (1,3,8),true,(130649/1000000)⟩, ⟨areaIndex (2,8,9),true,(18023/125000)⟩,
   ⟨areaIndex (1,8,9),true,(36909/250000)⟩, ⟨areaIndex (0,5,8),true,(26599/200000)⟩, ⟨areaIndex (0,4,8),true,(23907/200000)⟩,
   ⟨areaIndex (3,4,7),false,(262363/500000)⟩, ⟨areaIndex (0,1,7),true,(63193/500000)⟩, ⟨areaIndex (3,5,7),false,(629137/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(91451/250000)⟩, ⟨areaIndex (1,7,8),true,(104827/1000000)⟩, ⟨areaIndex (2,7,9),true,(145203/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 35,[16, 236],⟨areaIndex (2,3,5),true,(179429/250000)⟩⟩, .regular ⟨.polynomial 38,[275, 264, 17],⟨areaIndex (0,2,8),true,(151933/500000)⟩⟩,
   .regular ⟨.polynomial 39,[270, 7, 243],⟨areaIndex (0,3,4),true,(61107/200000)⟩⟩, .regular ⟨.polynomial 1,[271, 7, 241],⟨areaIndex (0,3,5),true,(63799/200000)⟩⟩,
   .regular ⟨.polynomial 2,[273, 266, 18],⟨areaIndex (0,3,9),true,(313677/1000000)⟩⟩, .regular ⟨.polynomial 40,[6, 255, 246],⟨areaIndex (1,3,4),true,(316649/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[256, 9, 236],⟨areaIndex (1,4,9),true,(83409/250000)⟩⟩, .regular ⟨.polynomial 46,[33, 252, 22],⟨areaIndex (2,4,5),true,(160713/500000)⟩⟩,
   .regular ⟨.polynomial 5,[255, 10, 238],⟨areaIndex (2,4,9),true,(41273/125000)⟩⟩, .regular ⟨.polynomial 42,[254, 20, 237],⟨areaIndex (2,5,9),true,(331203/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[7, 272, 279, 276, 226],⟨areaIndex (0,4,7),true,(59047/500000)⟩⟩, .regular ⟨.polynomial 9,[271, 248, 11, 259, 182],⟨areaIndex (1,3,9),true,(50431/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(50431/500000)⟩, ⟨areaIndex (0,4,7),true,(59047/500000)⟩, ⟨areaIndex (2,5,9),true,(331203/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(41273/125000)⟩, ⟨areaIndex (2,4,5),true,(160713/500000)⟩, ⟨areaIndex (1,4,9),true,(83409/250000)⟩,
   ⟨areaIndex (1,3,4),true,(316649/1000000)⟩, ⟨areaIndex (0,3,9),true,(313677/1000000)⟩, ⟨areaIndex (0,3,5),true,(63799/200000)⟩,
   ⟨areaIndex (0,3,4),true,(61107/200000)⟩, ⟨areaIndex (0,2,8),true,(151933/500000)⟩, ⟨areaIndex (2,3,5),true,(179429/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 43,[11, 248, 24, 250, 20],⟨areaIndex (2,3,8),true,(6671/50000)⟩⟩, .regular ⟨.polynomial 11,[271, 33, 13, 258, 184],⟨areaIndex (1,5,7),true,(101263/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[41, 5, 280, 269, 223],⟨areaIndex (0,2,9),true,(120523/1000000)⟩⟩, .regular ⟨.polynomial 18,[6, 22, 281, 272, 0, 266, 236],⟨areaIndex (1,7,9),true,(66631/500000)⟩⟩,
   .regular ⟨.polynomial 47,[36, 263, 252, 8, 254, 42, 33],⟨areaIndex (5,7,8),true,(4861/50000)⟩⟩, .regular ⟨.polynomial 19,[11, 262, 259, 275, 268, 16, 35],⟨areaIndex (1,3,7),true,(179451/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[300, 249, 273, 7, 3, 269, 27],⟨areaIndex (0,1,9),true,(32899/250000)⟩⟩, .regular ⟨.polynomial 20,[279, 34, 18, 270, 277, 261, 230],⟨areaIndex (2,4,7),true,(105191/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[27, 9, 271],⟨areaIndex (0,1,4),true,(8437/25000)⟩⟩, .regular ⟨.polynomial 24,[295, 10, 1],⟨areaIndex (0,2,4),true,(63257/200000)⟩⟩,
   .regular ⟨.polynomial 45,[273, 8, 37],⟨areaIndex (1,4,5),true,(63503/200000)⟩⟩, .regular ⟨.polynomial 29,[10, 270, 264],⟨areaIndex (2,3,4),true,(15971/50000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(15971/50000)⟩, ⟨areaIndex (1,4,5),true,(63503/200000)⟩, ⟨areaIndex (0,2,4),true,(63257/200000)⟩,
   ⟨areaIndex (0,1,4),true,(8437/25000)⟩, ⟨areaIndex (2,4,7),true,(105191/1000000)⟩, ⟨areaIndex (0,1,9),true,(32899/250000)⟩,
   ⟨areaIndex (1,3,7),true,(179451/1000000)⟩, ⟨areaIndex (5,7,8),true,(4861/50000)⟩, ⟨areaIndex (1,7,9),true,(66631/500000)⟩,
   ⟨areaIndex (0,2,9),true,(120523/1000000)⟩, ⟨areaIndex (1,5,7),true,(101263/1000000)⟩, ⟨areaIndex (2,3,8),true,(6671/50000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 30,[4, 269, 39],⟨areaIndex (2,4,5),true,(321443/1000000)⟩⟩, .regular ⟨.polynomial 48,[263, 261, 8],⟨areaIndex (3,5,7),true,(14161/50000)⟩⟩,
   .regular ⟨.polynomial 32,[25],⟨areaIndex (3,4,5),false,(70571/250000)⟩⟩, .regular ⟨.polynomial 33,[3],⟨areaIndex (2,4,5),false,(34029/50000)⟩⟩,
   .regular ⟨.polynomial 33,[3],⟨areaIndex (2,3,4),false,(678557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[254, 280, 18, 36, 27, 285, 276],⟨areaIndex (2,7,8),true,(11787/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[43, 40, 293, 37, 297, 7, 264],⟨areaIndex (4,5,7),true,(12329/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[181, 1, 294, 305, 26, 279, 266],⟨areaIndex (3,7,9),true,(7981/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[247, 262, 293, 37, 257, 255],⟨areaIndex (0,1,8),false,(68931/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[243, 2, 19, 284, 293, 9, 32],⟨areaIndex (2,3,7),true,(18491/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[244, 3, 20, 285, 289, 25, 24],⟨areaIndex (2,7,9),true,(145373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 276, 282, 22, 292, 17, 286],⟨areaIndex (1,7,8),true,(6553/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(6553/62500)⟩, ⟨areaIndex (2,7,9),true,(145373/1000000)⟩, ⟨areaIndex (2,3,7),true,(18491/100000)⟩,
   ⟨areaIndex (0,1,8),false,(68931/100000)⟩, ⟨areaIndex (3,7,9),true,(7981/62500)⟩, ⟨areaIndex (4,5,7),true,(12329/100000)⟩,
   ⟨areaIndex (2,7,8),true,(11787/100000)⟩, ⟨areaIndex (2,3,4),false,(678557/1000000)⟩, ⟨areaIndex (2,4,5),false,(34029/50000)⟩,
   ⟨areaIndex (3,4,5),false,(70571/250000)⟩, ⟨areaIndex (3,5,7),true,(14161/50000)⟩, ⟨areaIndex (2,4,5),true,(321443/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[207, 10, 281, 2, 12, 8],⟨areaIndex (2,4,7),false,(365527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[208, 11, 282, 3, 208],⟨areaIndex (3,5,7),false,(62909/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[10, 7, 283, 18, 320, 17, 318],⟨areaIndex (0,1,7),true,(126407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 8, 284, 19, 10, 12],⟨areaIndex (3,4,7),false,(262293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[245, 270, 42, 287, 18, 306],⟨areaIndex (0,4,8),true,(119537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 273, 277, 282, 37, 308, 306],⟨areaIndex (0,5,8),true,(16633/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 274, 278, 283, 30, 35, 26],⟨areaIndex (1,8,9),true,(4621/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 275, 279, 284, 291, 34, 8],⟨areaIndex (2,8,9),true,(144333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[6, 27, 280, 282, 44, 26],⟨areaIndex (1,3,8),true,(65351/500000)⟩⟩, .regular ⟨.polynomial 34,[9, 281],⟨areaIndex (1,3,5),true,(352349/500000)⟩⟩,
   .regular ⟨.polynomial 35,[16, 282],⟨areaIndex (2,3,5),true,(17943/25000)⟩⟩, .regular ⟨.polynomial 36,[8, 36, 298],⟨areaIndex (0,1,4),true,(337501/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(337501/1000000)⟩, ⟨areaIndex (2,3,5),true,(17943/25000)⟩, ⟨areaIndex (1,3,5),true,(352349/500000)⟩,
   ⟨areaIndex (1,3,8),true,(65351/500000)⟩, ⟨areaIndex (2,8,9),true,(144333/1000000)⟩, ⟨areaIndex (1,8,9),true,(4621/31250)⟩,
   ⟨areaIndex (0,5,8),true,(16633/125000)⟩, ⟨areaIndex (0,4,8),true,(119537/1000000)⟩, ⟨areaIndex (3,4,7),false,(262293/500000)⟩,
   ⟨areaIndex (0,1,7),true,(126407/1000000)⟩, ⟨areaIndex (3,5,7),false,(62909/100000)⟩, ⟨areaIndex (2,4,7),false,(365527/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 38,[322, 311, 18],⟨areaIndex (0,2,8),true,(30387/100000)⟩⟩, .regular ⟨.polynomial 1,[317, 7, 287],⟨areaIndex (0,3,5),true,(39883/125000)⟩⟩,
   .regular ⟨.polynomial 2,[319, 312, 18],⟨areaIndex (0,3,9),true,(9803/31250)⟩⟩, .regular ⟨.polynomial 40,[6, 301, 292],⟨areaIndex (1,3,4),true,(158351/500000)⟩⟩,
   .regular ⟨.polynomial 41,[302, 9, 282],⟨areaIndex (1,4,9),true,(20867/62500)⟩⟩, .regular ⟨.polynomial 46,[33, 298, 22],⟨areaIndex (2,4,5),true,(321481/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[301, 10, 284],⟨areaIndex (2,4,9),true,(330333/1000000)⟩⟩, .regular ⟨.polynomial 42,[300, 20, 283],⟨areaIndex (2,5,9),true,(331373/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[316, 293, 10, 304, 227],⟨areaIndex (1,3,9),true,(1576/15625)⟩⟩, .regular ⟨.polynomial 43,[10, 293, 23, 295, 19],⟨areaIndex (2,3,8),true,(66719/500000)⟩⟩,
   .regular ⟨.polynomial 11,[316, 32, 12, 303, 229],⟨areaIndex (1,5,7),true,(6331/62500)⟩⟩, .regular ⟨.polynomial 15,[40, 4, 325, 314, 268],⟨areaIndex (0,2,9),true,(60389/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(60389/500000)⟩, ⟨areaIndex (1,5,7),true,(6331/62500)⟩, ⟨areaIndex (2,3,8),true,(66719/500000)⟩,
   ⟨areaIndex (1,3,9),true,(1576/15625)⟩, ⟨areaIndex (2,5,9),true,(331373/1000000)⟩, ⟨areaIndex (2,4,9),true,(330333/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(321481/1000000)⟩, ⟨areaIndex (1,4,9),true,(20867/62500)⟩, ⟨areaIndex (1,3,4),true,(158351/500000)⟩,
   ⟨areaIndex (0,3,9),true,(9803/31250)⟩, ⟨areaIndex (0,3,5),true,(39883/125000)⟩, ⟨areaIndex (0,2,8),true,(30387/100000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 18,[5, 21, 326, 317, 0, 311, 281],⟨areaIndex (1,7,9),true,(66659/500000)⟩⟩, .regular ⟨.polynomial 47,[35, 308, 297, 7, 299, 41, 32],⟨areaIndex (5,7,8),true,(48647/500000)⟩⟩,
   .regular ⟨.polynomial 19,[10, 307, 304, 320, 313, 15, 34],⟨areaIndex (1,3,7),true,(44869/250000)⟩⟩, .regular ⟨.polynomial 44,[345, 294, 318, 52, 3, 314, 26],⟨areaIndex (0,1,9),true,(1647/12500)⟩⟩,
   .regular ⟨.polynomial 20,[324, 33, 17, 315, 322, 306, 275],⟨areaIndex (2,4,7),true,(52597/500000)⟩⟩, .regular ⟨.polynomial 45,[316, 6, 34],⟨areaIndex (1,4,5),true,(158793/500000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 313, 307],⟨areaIndex (2,3,4),true,(159719/500000)⟩⟩, .regular ⟨.polynomial 30,[2, 312, 36],⟨areaIndex (2,4,5),true,(80371/250000)⟩⟩,
   .regular ⟨.polynomial 48,[306, 304, 6],⟨areaIndex (3,5,7),true,(141647/500000)⟩⟩, .regular ⟨.polynomial 32,[22],⟨areaIndex (3,4,5),false,(7057/25000)⟩⟩,
   .regular ⟨.polynomial 33,[3],⟨areaIndex (2,4,5),false,(340281/500000)⟩⟩, .regular ⟨.polynomial 33,[3],⟨areaIndex (2,3,4),false,(169629/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(169629/250000)⟩, ⟨areaIndex (2,4,5),false,(340281/500000)⟩, ⟨areaIndex (3,4,5),false,(7057/25000)⟩,
   ⟨areaIndex (3,5,7),true,(141647/500000)⟩, ⟨areaIndex (2,4,5),true,(80371/250000)⟩, ⟨areaIndex (2,3,4),true,(159719/500000)⟩,
   ⟨areaIndex (1,4,5),true,(158793/500000)⟩, ⟨areaIndex (2,4,7),true,(52597/500000)⟩, ⟨areaIndex (0,1,9),true,(1647/12500)⟩,
   ⟨areaIndex (1,3,7),true,(44869/250000)⟩, ⟨areaIndex (5,7,8),true,(48647/500000)⟩, ⟨areaIndex (1,7,9),true,(66659/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[297, 323, 61, 33, 23, 328, 319],⟨areaIndex (2,7,8),true,(117871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[40, 37, 336, 34, 340, 7, 307],⟨areaIndex (4,5,7),true,(1233/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[224, 1, 337, 348, 23, 322, 309],⟨areaIndex (3,7,9),true,(1277/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[290, 305, 336, 34, 300, 298],⟨areaIndex (0,1,8),false,(689309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[286, 2, 17, 327, 336, 9, 29],⟨areaIndex (2,3,7),true,(184921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[287, 3, 18, 328, 332, 22, 21],⟨areaIndex (2,7,9),true,(18177/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 319, 325, 20, 335, 15, 329],⟨areaIndex (1,7,8),true,(26213/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[250, 10, 324, 2, 337, 33],⟨areaIndex (1,5,7),true,(12663/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[251, 11, 325, 3, 13, 9],⟨areaIndex (2,4,7),false,(365459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[252, 12, 326, 4, 252],⟨areaIndex (3,5,7),false,(629079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[11, 8, 327, 17, 364, 34, 362],⟨areaIndex (0,1,7),true,(126411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 9, 328, 18, 11, 13],⟨areaIndex (3,4,7),false,(10491/20000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(10491/20000)⟩, ⟨areaIndex (0,1,7),true,(126411/1000000)⟩, ⟨areaIndex (3,5,7),false,(629079/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(365459/1000000)⟩, ⟨areaIndex (1,5,7),true,(12663/125000)⟩, ⟨areaIndex (1,7,8),true,(26213/250000)⟩,
   ⟨areaIndex (2,7,9),true,(18177/125000)⟩, ⟨areaIndex (2,3,7),true,(184921/1000000)⟩, ⟨areaIndex (0,1,8),false,(689309/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(1277/10000)⟩, ⟨areaIndex (4,5,7),true,(1233/10000)⟩, ⟨areaIndex (2,7,8),true,(117871/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 316, 320, 325, 34, 351, 349],⟨areaIndex (0,5,8),true,(133079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[1, 317, 321, 326, 28, 32, 24],⟨areaIndex (1,8,9),true,(147929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 318, 322, 327, 334, 31, 8],⟨areaIndex (2,8,9),true,(14437/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[5, 25, 323, 325, 41, 24],⟨areaIndex (1,3,8),true,(16339/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 26, 324, 326, 41, 11],⟨areaIndex (2,3,8),true,(66721/500000)⟩⟩, .regular ⟨.polynomial 34,[10, 325],⟨areaIndex (1,3,5),true,(352351/500000)⟩⟩,
   .regular ⟨.polynomial 35,[17, 326],⟨areaIndex (2,3,5),true,(717721/1000000)⟩⟩, .regular ⟨.polynomial 35,[262, 18],⟨areaIndex (3,7,8),false,(282279/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 81, 343],⟨areaIndex (0,1,4),true,(67501/200000)⟩⟩, .regular ⟨.polynomial 1,[361, 8, 331],⟨areaIndex (0,3,5),true,(319079/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 344, 335],⟨areaIndex (1,3,4),true,(39589/125000)⟩⟩, .regular ⟨.polynomial 49,[346, 15, 21],⟨areaIndex (1,4,5),true,(79401/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(79401/250000)⟩, ⟨areaIndex (1,3,4),true,(39589/125000)⟩, ⟨areaIndex (0,3,5),true,(319079/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(67501/200000)⟩, ⟨areaIndex (3,7,8),false,(282279/1000000)⟩, ⟨areaIndex (2,3,5),true,(717721/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(352351/500000)⟩, ⟨areaIndex (2,3,8),true,(66721/500000)⟩, ⟨areaIndex (1,3,8),true,(16339/125000)⟩,
   ⟨areaIndex (2,8,9),true,(14437/100000)⟩, ⟨areaIndex (1,8,9),true,(147929/1000000)⟩, ⟨areaIndex (0,5,8),true,(133079/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 41,[346, 10, 326],⟨areaIndex (1,4,9),true,(333929/1000000)⟩⟩, .regular ⟨.polynomial 50,[8, 344, 338],⟨areaIndex (2,3,4),true,(159721/500000)⟩⟩,
   .regular ⟨.polynomial 46,[33, 343, 24],⟨areaIndex (2,4,5),true,(160747/500000)⟩⟩, .regular ⟨.polynomial 5,[346, 12, 329],⟨areaIndex (2,4,9),true,(33037/100000)⟩⟩,
   .regular ⟨.polynomial 42,[345, 22, 328],⟨areaIndex (2,5,9),true,(41427/125000)⟩⟩, .regular ⟨.polynomial 15,[37, 1, 367, 356, 310],⟨areaIndex (0,2,9),true,(30211/250000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 19, 368, 359, 0, 353, 323],⟨areaIndex (1,7,9),true,(33333/250000)⟩⟩, .regular ⟨.polynomial 47,[34, 350, 339, 4, 341, 38, 31],⟨areaIndex (5,7,8),true,(3041/31250)⟩⟩,
   .regular ⟨.polynomial 19,[9, 349, 346, 362, 355, 13, 33],⟨areaIndex (1,3,7),true,(89741/500000)⟩⟩, .regular ⟨.polynomial 44,[387, 336, 360, 94, 3, 356, 24],⟨areaIndex (0,1,9),true,(65901/500000)⟩⟩,
   .regular ⟨.polynomial 20,[366, 32, 15, 357, 364, 348, 317],⟨areaIndex (2,4,7),true,(21039/200000)⟩⟩, .regular ⟨.polynomial 24,[381, 96, 0],⟨areaIndex (0,2,4),true,(316289/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(316289/1000000)⟩, ⟨areaIndex (2,4,7),true,(21039/200000)⟩, ⟨areaIndex (0,1,9),true,(65901/500000)⟩,
   ⟨areaIndex (1,3,7),true,(89741/500000)⟩, ⟨areaIndex (5,7,8),true,(3041/31250)⟩, ⟨areaIndex (1,7,9),true,(33333/250000)⟩,
   ⟨areaIndex (0,2,9),true,(30211/250000)⟩, ⟨areaIndex (2,5,9),true,(41427/125000)⟩, ⟨areaIndex (2,4,9),true,(33037/100000)⟩,
   ⟨areaIndex (2,4,5),true,(160747/500000)⟩, ⟨areaIndex (2,3,4),true,(159721/500000)⟩, ⟨areaIndex (1,4,9),true,(333929/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 30,[1, 353, 34],⟨areaIndex (2,4,5),true,(64299/200000)⟩⟩, .regular ⟨.polynomial 48,[347, 345, 5],⟨areaIndex (3,5,7),true,(17707/62500)⟩⟩,
   .regular ⟨.polynomial 32,[19],⟨areaIndex (3,4,5),false,(282279/1000000)⟩⟩, .regular ⟨.polynomial 33,[13],⟨areaIndex (2,4,5),false,(340279/500000)⟩⟩,
   .regular ⟨.polynomial 33,[3],⟨areaIndex (2,3,4),false,(135701/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[37, 34, 376, 30, 380, 17, 347],⟨areaIndex (4,5,7),true,(123303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[324, 0, 34, 365, 374, 16, 23],⟨areaIndex (2,3,7),true,(46231/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[325, 1, 35, 366, 370, 15, 14],⟨areaIndex (2,7,9),true,(145427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[3, 357, 363, 27, 373, 11, 367],⟨areaIndex (1,7,8),true,(104853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[288, 7, 362, 2, 375, 27],⟨areaIndex (1,5,7),true,(50653/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[289, 8, 363, 3, 20, 6],⟨areaIndex (2,4,7),false,(182721/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[290, 9, 364, 4, 290],⟨areaIndex (3,5,7),false,(157269/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(157269/250000)⟩, ⟨areaIndex (2,4,7),false,(182721/500000)⟩, ⟨areaIndex (1,5,7),true,(50653/500000)⟩,
   ⟨areaIndex (1,7,8),true,(104853/1000000)⟩, ⟨areaIndex (2,7,9),true,(145427/1000000)⟩, ⟨areaIndex (2,3,7),true,(46231/250000)⟩,
   ⟨areaIndex (4,5,7),true,(123303/1000000)⟩, ⟨areaIndex (2,3,4),false,(135701/200000)⟩, ⟨areaIndex (2,4,5),false,(340279/500000)⟩,
   ⟨areaIndex (3,4,5),false,(282279/1000000)⟩, ⟨areaIndex (3,5,7),true,(17707/62500)⟩, ⟨areaIndex (2,4,5),true,(64299/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[8, 6, 365, 13, 402, 27, 400],⟨areaIndex (0,1,7),true,(31603/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 7, 366, 14, 8, 10],⟨areaIndex (3,4,7),false,(524541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[327, 352, 35, 369, 14, 388],⟨areaIndex (0,4,8),true,(59769/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 355, 359, 364, 29, 390, 388],⟨areaIndex (0,5,8),true,(133083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 356, 360, 365, 67, 27, 21],⟨areaIndex (1,8,9),true,(73971/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 357, 361, 366, 373, 25, 9],⟨areaIndex (2,8,9),true,(7219/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[6, 22, 362, 364, 36, 21],⟨areaIndex (1,3,8),true,(65357/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[7, 23, 363, 365, 36, 12],⟨areaIndex (2,3,8),true,(133443/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 364],⟨areaIndex (1,3,5),true,(704703/1000000)⟩⟩, .regular ⟨.polynomial 39,[397, 6, 370],⟨areaIndex (0,3,4),true,(152769/500000)⟩⟩,
   .regular ⟨.polynomial 1,[398, 6, 368],⟨areaIndex (0,3,5),true,(319083/1000000)⟩⟩, .regular ⟨.polynomial 40,[4, 381, 372],⟨areaIndex (1,3,4),true,(158357/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(158357/500000)⟩, ⟨areaIndex (0,3,5),true,(319083/1000000)⟩, ⟨areaIndex (0,3,4),true,(152769/500000)⟩,
   ⟨areaIndex (1,3,5),true,(704703/1000000)⟩, ⟨areaIndex (2,3,8),true,(133443/1000000)⟩, ⟨areaIndex (1,3,8),true,(65357/500000)⟩,
   ⟨areaIndex (2,8,9),true,(7219/50000)⟩, ⟨areaIndex (1,8,9),true,(73971/500000)⟩, ⟨areaIndex (0,5,8),true,(133083/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(59769/500000)⟩, ⟨areaIndex (3,4,7),false,(524541/1000000)⟩, ⟨areaIndex (0,1,7),true,(31603/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 41,[382, 7, 362],⟨areaIndex (1,4,9),true,(166971/500000)⟩⟩, .regular ⟨.polynomial 50,[5, 380, 374],⟨areaIndex (2,3,4),true,(319443/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[305, 6, 372],⟨areaIndex (2,5,8),false,(680557/1000000)⟩⟩, .regular ⟨.polynomial 46,[28, 380, 21],⟨areaIndex (2,4,5),true,(160749/500000)⟩⟩,
   .regular ⟨.polynomial 5,[383, 10, 366],⟨areaIndex (2,4,9),true,(16519/50000)⟩⟩, .regular ⟨.polynomial 42,[382, 21, 365],⟨areaIndex (2,5,9),true,(331427/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[8, 400, 407, 404, 354],⟨areaIndex (0,4,7),true,(23619/200000)⟩⟩, .regular ⟨.polynomial 15,[33, 2, 405, 394, 348],⟨areaIndex (0,2,9),true,(120861/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[3, 19, 406, 397, 0, 391, 361],⟨areaIndex (1,7,9),true,(16667/125000)⟩⟩, .regular ⟨.polynomial 47,[31, 388, 377, 5, 379, 34, 28],⟨areaIndex (5,7,8),true,(97317/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[10, 387, 384, 400, 393, 51, 30],⟨areaIndex (1,3,7),true,(44871/250000)⟩⟩, .regular ⟨.polynomial 44,[425, 374, 398, 4, 3, 394, 24],⟨areaIndex (0,1,9),true,(32953/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(32953/250000)⟩, ⟨areaIndex (1,3,7),true,(44871/250000)⟩, ⟨areaIndex (5,7,8),true,(97317/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(16667/125000)⟩, ⟨areaIndex (0,2,9),true,(120861/1000000)⟩, ⟨areaIndex (0,4,7),true,(23619/200000)⟩,
   ⟨areaIndex (2,5,9),true,(331427/1000000)⟩, ⟨areaIndex (2,4,9),true,(16519/50000)⟩, ⟨areaIndex (2,4,5),true,(160749/500000)⟩,
   ⟨areaIndex (2,5,8),false,(680557/1000000)⟩, ⟨areaIndex (2,3,4),true,(319443/1000000)⟩, ⟨areaIndex (1,4,9),true,(166971/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 20,[404, 30, 53, 395, 402, 386, 355],⟨areaIndex (2,4,7),true,(26299/250000)⟩⟩, .regular ⟨.polynomial 21,[24, 414, 2],⟨areaIndex (0,1,3),true,(24931/62500)⟩⟩,
   .regular ⟨.polynomial 22,[25, 7, 397],⟨areaIndex (0,1,4),true,(337507/1000000)⟩⟩, .regular ⟨.polynomial 30,[2, 392, 33],⟨areaIndex (2,4,5),true,(321499/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[386, 384, 6],⟨areaIndex (3,5,7),true,(283317/1000000)⟩⟩, .regular ⟨.polynomial 33,[15],⟨areaIndex (2,4,5),false,(680557/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[2],⟨areaIndex (2,3,4),false,(678501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[361, 37, 33, 402, 411, 17, 60],⟨areaIndex (2,3,7),true,(7397/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[362, 38, 34, 403, 407, 15, 14],⟨areaIndex (2,7,9),true,(14543/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[2, 394, 400, 25, 410, 10, 404],⟨areaIndex (1,7,8),true,(52427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[325, 5, 399, 2, 412, 25],⟨areaIndex (1,5,7),true,(101307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[326, 6, 400, 3, 21, 5],⟨areaIndex (2,4,7),false,(182719/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(182719/500000)⟩, ⟨areaIndex (1,5,7),true,(101307/1000000)⟩, ⟨areaIndex (1,7,8),true,(52427/500000)⟩,
   ⟨areaIndex (2,7,9),true,(14543/100000)⟩, ⟨areaIndex (2,3,7),true,(7397/40000)⟩, ⟨areaIndex (2,3,4),false,(678501/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(680557/1000000)⟩, ⟨areaIndex (3,5,7),true,(283317/1000000)⟩, ⟨areaIndex (2,4,5),true,(321499/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(337507/1000000)⟩, ⟨areaIndex (0,1,3),true,(24931/62500)⟩, ⟨areaIndex (2,4,7),true,(26299/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[327, 7, 401, 4, 327],⟨areaIndex (3,5,7),false,(25163/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[7, 43, 402, 12, 6, 46],⟨areaIndex (3,4,7),false,(524537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[8, 44, 403, 13, 8],⟨areaIndex (4,5,7),false,(482361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 391, 395, 400, 28, 426, 424],⟨areaIndex (0,5,8),true,(33271/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 392, 396, 401, 103, 27, 19],⟨areaIndex (1,8,9),true,(29589/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 393, 397, 402, 409, 24, 8],⟨areaIndex (2,8,9),true,(144383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,3,4, true⟩,[4, 394, 398, 403, 4],⟨areaIndex (3,4,8),false,(338537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,3,5, true⟩,[5, 395, 399, 404, 406, 6],⟨areaIndex (3,5,8),false,(194759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[6, 396, 400, 405, 53, 5],⟨areaIndex (4,5,8),false,(72273/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,7, true⟩,[8, 23, 401, 403, 8],⟨areaIndex (5,7,8),false,(17723/40000)⟩⟩,
   .regular ⟨.polynomial 52,[90, 429, 12],⟨areaIndex (0,1,7),false,(98291/200000)⟩⟩, .regular ⟨.polynomial 53,[441, 436, 15],⟨areaIndex (0,2,3),true,(14837/40000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(14837/40000)⟩, ⟨areaIndex (0,1,7),false,(98291/200000)⟩, ⟨areaIndex (5,7,8),false,(17723/40000)⟩,
   ⟨areaIndex (4,5,8),false,(72273/200000)⟩, ⟨areaIndex (3,5,8),false,(194759/500000)⟩, ⟨areaIndex (3,4,8),false,(338537/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(144383/1000000)⟩, ⟨areaIndex (1,8,9),true,(29589/200000)⟩, ⟨areaIndex (0,5,8),true,(33271/250000)⟩,
   ⟨areaIndex (4,5,7),false,(482361/1000000)⟩, ⟨areaIndex (3,4,7),false,(524537/1000000)⟩, ⟨areaIndex (3,5,7),false,(25163/40000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 1,[436, 8, 406],⟨areaIndex (0,3,5),true,(79771/250000)⟩⟩, .regular ⟨.polynomial 41,[419, 8, 399],⟨areaIndex (1,4,9),true,(66789/200000)⟩⟩,
   .regular ⟨.polynomial 5,[417, 8, 400],⟨areaIndex (2,4,9),true,(330383/1000000)⟩⟩, .regular ⟨.polynomial 42,[416, 18, 399],⟨areaIndex (2,5,9),true,(33143/100000)⟩⟩,
   .regular ⟨.polynomial 54,[452, 81, 3, 430, 383],⟨areaIndex (0,2,5),true,(4869/50000)⟩⟩, .regular ⟨.polynomial 15,[29, 2, 439, 428, 382],⟨areaIndex (0,2,9),true,(24173/200000)⟩⟩,
   .regular ⟨.polynomial 47,[25, 421, 410, 26, 412, 29, 23],⟨areaIndex (5,7,8),true,(97319/1000000)⟩⟩, .regular ⟨.polynomial 44,[457, 406, 430, 36, 1, 426, 19],⟨areaIndex (0,1,9),true,(26363/200000)⟩⟩,
   .regular ⟨.polynomial 55,[421, 103, 1],⟨areaIndex (2,5,8),true,(30819/100000)⟩⟩, .regular ⟨.polynomial 48,[415, 413, 2],⟨areaIndex (3,5,7),true,(283319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[389, 0, 23, 35, 389],⟨areaIndex (1,5,7),false,(65921/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[389, 65, 24, 430, 434, 8, 7],⟨areaIndex (2,7,9),true,(145431/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(145431/1000000)⟩, ⟨areaIndex (1,5,7),false,(65921/125000)⟩, ⟨areaIndex (3,5,7),true,(283319/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(30819/100000)⟩, ⟨areaIndex (0,1,9),true,(26363/200000)⟩, ⟨areaIndex (5,7,8),true,(97319/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(24173/200000)⟩, ⟨areaIndex (0,2,5),true,(4869/50000)⟩, ⟨areaIndex (2,5,9),true,(33143/100000)⟩,
   ⟨areaIndex (2,4,9),true,(330383/1000000)⟩, ⟨areaIndex (1,4,9),true,(66789/200000)⟩, ⟨areaIndex (0,3,5),true,(79771/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, true⟩,[351, 2, 425, 28, 394, 393],⟨areaIndex (1,2,7),false,(4201/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[352, 3, 426, 29, 352],⟨areaIndex (2,3,7),false,(530681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[353, 4, 427, 30, 48, 32],⟨areaIndex (2,4,7),false,(365437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, true⟩,[354, 5, 428, 31, 390, 387],⟨areaIndex (2,7,9),false,(547261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[355, 422, 7, 56, 16, 401],⟨areaIndex (0,3,8),false,(452797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[27, 417, 421, 426, 128, 15, 44],⟨areaIndex (1,8,9),true,(73973/500000)⟩⟩,
   .regular ⟨.polynomial 41,[436, 0, 416],⟨areaIndex (1,4,9),true,(166973/500000)⟩⟩, .regular ⟨.polynomial 42,[432, 7, 415],⟨areaIndex (2,5,9),true,(331431/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 17, 454, 443, 397],⟨areaIndex (0,2,9),true,(60433/500000)⟩⟩, .regular ⟨.polynomial 18,[18, 68, 455, 446, 0, 440, 410],⟨areaIndex (1,7,9),true,(133337/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(133337/1000000)⟩, ⟨areaIndex (0,2,9),true,(60433/500000)⟩, ⟨areaIndex (2,5,9),true,(331431/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(166973/500000)⟩, ⟨areaIndex (1,8,9),true,(73973/500000)⟩, ⟨areaIndex (0,3,8),false,(452797/1000000)⟩,
   ⟨areaIndex (2,7,9),false,(547261/1000000)⟩, ⟨areaIndex (2,4,7),false,(365437/1000000)⟩, ⟨areaIndex (2,3,7),false,(530681/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(4201/8000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(24931/62500)⟩, ⟨areaIndex (0,1,4),true,(337507/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(4928086347/6250000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩,
   ⟨areaIndex (0,1,7),true,(31603/250000)⟩, ⟨areaIndex (0,1,7),false,(98291/200000)⟩, ⟨areaIndex (0,2,3),true,(14837/40000)⟩,
   ⟨areaIndex (0,2,3),false,(220056613617/250000000000)⟩, ⟨areaIndex (0,2,5),true,(4869/50000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(60433/500000)⟩, ⟨areaIndex (0,2,9),false,(162080991/250000000)⟩,
   ⟨areaIndex (0,3,5),true,(79771/250000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),false,(452797/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(23619/200000)⟩, ⟨areaIndex (0,4,7),false,(508137/1000000)⟩, ⟨areaIndex (0,4,8),true,(59769/500000)⟩,
   ⟨areaIndex (0,4,8),false,(508137/1000000)⟩, ⟨areaIndex (0,5,8),true,(33271/250000)⟩, ⟨areaIndex (0,5,8),false,(694137/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,7,8),false,(280287/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,7),false,(4201/8000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(158357/500000)⟩, ⟨areaIndex (1,3,7),true,(44871/250000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(166973/500000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,5,7),true,(101307/1000000)⟩, ⟨areaIndex (1,5,7),false,(65921/125000)⟩, ⟨areaIndex (1,7,9),true,(133337/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(678501/1000000)⟩, ⟨areaIndex (2,3,5),true,(717721/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(7397/40000)⟩, ⟨areaIndex (2,3,7),false,(530681/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (2,4,5),true,(321499/1000000)⟩, ⟨areaIndex (2,4,5),false,(680557/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(26299/250000)⟩, ⟨areaIndex (2,4,7),false,(365437/1000000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(330383/1000000)⟩, ⟨areaIndex (2,4,9),false,(157199911083/200000000000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(30819/100000)⟩, ⟨areaIndex (2,5,8),false,(680557/1000000)⟩, ⟨areaIndex (2,5,9),true,(331431/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(212177179/250000000)⟩, ⟨areaIndex (2,7,9),true,(145431/1000000)⟩, ⟨areaIndex (2,7,9),false,(547261/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(144383/1000000)⟩, ⟨areaIndex (2,8,9),false,(3/5)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(282279/1000000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),false,(338537/1000000)⟩, ⟨areaIndex (3,5,7),true,(283319/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),false,(194759/500000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),false,(282279/1000000)⟩, ⟨areaIndex (3,7,9),true,(1277/10000)⟩, ⟨areaIndex (3,7,9),false,(601137/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),false,(72273/200000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),false,(330587/500000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(97319/1000000)⟩, ⟨areaIndex (5,7,8),false,(17723/40000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmpppmStage0
