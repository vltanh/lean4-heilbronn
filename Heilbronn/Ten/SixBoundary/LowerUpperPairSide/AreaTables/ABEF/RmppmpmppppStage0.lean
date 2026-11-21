module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmpmpppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmppppStage0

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
   Bracket.fact (5,8,9) true, Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(212177179/250000000)⟩, ⟨areaIndex (2,4,9),false,(157199911083/200000000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (1,5,9),false,(191402832117/200000000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(162080991/250000000)⟩, ⟨areaIndex (0,2,8),false,(399059193453/500000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,9),false,(134331148793/200000000000)⟩, ⟨areaIndex (0,1,8),false,(369190274373/500000000000)⟩,
   ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(4928086347/6250000000)⟩, ⟨areaIndex (0,1,3),false,(203568307497/250000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (191402832117/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (134331148793/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (369190274373/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(2,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,5,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,5,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (2,5,9) 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,1,2,7,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨7,0,4,8,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨9,0,1,5,8⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨9,0,2,5,8⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨9,0,3,4,5⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨9,0,4,5,8⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 0 4 1 2 5 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 0 7 2 5 8 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 1 7 0 5 8 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 1 8 2 5 7 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 2 7 0 1 5 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 4 7 1 2 5 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 4 8 1 2 5 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 5 9 0 1 2 3

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 5 9 0 1 3 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 5 9 0 2 3 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 5 9 0 2 4 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 7 8 0 4 5 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,2,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (0,3,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,5,8,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,4,5,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,3,4,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,4,5,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,4,8,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,5,7,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (4,7,8,9)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (5,7,8,9)

def clause43 : Clause := [(relation43.index facts false).getD []]

def terms44 : SignedPoly := [((-1),[(0,1,8),(0,8,9)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,9)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms45 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((20164/15625),[(2,8,9)]), ((20164/15625),[(0,2,9)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 8) (b := 0)
        (c := 1) (d := 2) (e := 9) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 8) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms48 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(1,7,8)]), ((1),[(7,8,9)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation50 : Relation := .fan (0,1,4) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,1,8) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (0,3,4) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (0,3,5) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (0,3,9) 7

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (1,3,4) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (1,4,5) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (1,4,9) 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (1,5,8) 7

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (2,4,5) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (2,5,8) 7

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (3,4,7) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (3,5,7) 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨0,4,7,8,9⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨7,0,2,8,9⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 0 3 1 4 5 7

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 0 3 1 5 7 8

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 0 7 1 5 8 9

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 1 4 0 3 7 9

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 1 4 0 7 8 9

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 1 8 2 3 5 7

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 2 5 1 3 7 8

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 2 5 1 7 8 9

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 4 7 0 1 2 9

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 5 7 0 1 2 9

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 5 9 0 4 7 8

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 5 9 1 3 7 8

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 5 9 2 3 7 8

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 7 8 2 3 5 9

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .affine (0,7,8,9)

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .affine (2,5,8,9)

def clause82 : Clause := [(relation82.index facts true).getD []]

def terms83 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause83 : Clause := [(terms83.index facts).getD []]

theorem clause83_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause83).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms83 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms83,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms84 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,5,9)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause84 : Clause := [(terms84.index facts).getD []]

theorem clause84_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause84).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms84 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms84,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation85 : Relation := .fan (0,2,4) 7

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .fan (2,4,9) 8

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .fan (4,7,9) 8

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨7,0,1,8,9⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .six 2 4 3 5 7 8

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .six 2 4 3 7 8 9

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .six 2 5 1 3 4 7

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .six 2 7 0 5 8 9

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .six 5 9 1 2 4 8

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .affine (0,1,5,8)

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .affine (0,2,5,7)

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .affine (1,5,7,8)

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .affine (1,5,8,9)

def clause99 : Clause := [(relation99.index facts true).getD []]

def terms100 : SignedPoly := [((-1),[(0,5,7),(0,1,5)]), ((1023/1000),[(0,5,7)]), ((-1023/1000),[(1,5,7)])]

def clause100 : Clause := [(terms100.index facts).getD []]

theorem clause100_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause100).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms100 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms100,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms101 : SignedPoly := [((-1),[(0,4,5),(0,5,7)]), ((-20164/15625),[(0,4,5)]), ((20164/15625),[(4,5,7)])]

def clause101 : Clause := [(terms101.index facts).getD []]

theorem clause101_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause101).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms101 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 7)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 7) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 7) (W 3) (W 4) := by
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
  norm_num [terms101,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation102 : Relation := .fan (0,2,8) 7

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .fan (0,8,9) 7

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .fan (1,5,9) 8

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .plucker ⟨8,0,2,5,9⟩

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .six 1 8 0 3 7 9

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .affine (0,1,5,7)

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .affine (0,2,5,7)

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .affine (0,2,8,9)

def clause110 : Clause := [(relation110.index facts false).getD []]

def terms111 : SignedPoly := [((0),[]), ((1),[(0,4,5)]), ((-1),[(0,1,5)])]

def clause111 : Clause := [(terms111.index facts).getD []]

theorem clause111_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause111).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms111 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.1
  norm_num [terms111,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation112 : Relation := .fan (5,7,9) 8

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .plucker ⟨7,2,3,8,9⟩

def clause113 : Clause := [(relation113.index facts false).getD []]

def relation114 : Relation := .plucker ⟨8,0,1,5,9⟩

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .plucker ⟨8,0,1,7,9⟩

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .plucker ⟨8,0,4,7,9⟩

def clause116 : Clause := [(relation116.index facts false).getD []]

def relation117 : Relation := .plucker ⟨8,1,2,4,7⟩

def clause117 : Clause := [(relation117.index facts false).getD []]

def relation118 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause118 : Clause := [(relation118.index facts true).getD []]

def relation119 : Relation := .plucker ⟨8,1,3,7,9⟩

def clause119 : Clause := [(relation119.index facts true).getD []]

def relation120 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause120 : Clause := [(relation120.index facts true).getD []]

def relation121 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause121 : Clause := [(relation121.index facts true).getD []]

def relation122 : Relation := .six 0 3 1 5 8 9

def clause122 : Clause := [(relation122.index facts false).getD []]

def relation123 : Relation := .six 0 3 2 5 7 8

def clause123 : Clause := [(relation123.index facts true).getD []]

def relation124 : Relation := .six 0 3 2 5 8 9

def clause124 : Clause := [(relation124.index facts false).getD []]

def relation125 : Relation := .six 0 8 1 2 4 7

def clause125 : Clause := [(relation125.index facts true).getD []]

def relation126 : Relation := .six 0 8 1 2 5 7

def clause126 : Clause := [(relation126.index facts true).getD []]

def relation127 : Relation := .six 0 8 1 4 5 7

def clause127 : Clause := [(relation127.index facts true).getD []]

def relation128 : Relation := .six 1 4 0 5 7 8

def clause128 : Clause := [(relation128.index facts false).getD []]

def relation129 : Relation := .six 1 4 0 5 8 9

def clause129 : Clause := [(relation129.index facts true).getD []]

def relation130 : Relation := .six 1 4 3 7 8 9

def clause130 : Clause := [(relation130.index facts false).getD []]

def relation131 : Relation := .six 1 8 0 3 5 7

def clause131 : Clause := [(relation131.index facts false).getD []]

def relation132 : Relation := .six 3 7 1 5 8 9

def clause132 : Clause := [(relation132.index facts true).getD []]

def relation133 : Relation := .six 3 7 2 5 8 9

def clause133 : Clause := [(relation133.index facts true).getD []]

def relation134 : Relation := .six 8 9 1 2 5 7

def clause134 : Clause := [(relation134.index facts true).getD []]

def relation135 : Relation := .affine (0,1,7,8)

def clause135 : Clause := [(relation135.index facts false).getD []]

def relation136 : Relation := .affine (0,1,8,9)

def clause136 : Clause := [(relation136.index facts false).getD []]

def relation137 : Relation := .affine (1,3,5,7)

def clause137 : Clause := [(relation137.index facts true).getD []]

def relation138 : Relation := .affine (2,5,7,9)

def clause138 : Clause := [(relation138.index facts true).getD []]

def relation139 : Relation := .affine (3,5,7,9)

def clause139 : Clause := [(relation139.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135, clause136, clause137, clause138, clause139]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   clause83_holds S hs,
   clause84_holds S hs,
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   clause100_holds S hs,
   clause101_holds S hs,
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   clause111_holds S hs,
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation127 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation128 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation129 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation130 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation131 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation132 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation133 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation134 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation135 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation136 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation137 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation138 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation139 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 28],⟨areaIndex (7,8,9),false,(248859/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 47, 19],⟨areaIndex (0,4,7),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 47, 18],⟨areaIndex (0,5,8),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 34, 20],⟨areaIndex (2,7,9),false,(476709/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 34, 20],⟨areaIndex (2,8,9),false,(476709/1000000)⟩⟩, .regular ⟨.polynomial 5,[67, 54, 65, 59, 14],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 6,[68, 54, 65, 60, 16],⟨areaIndex (0,2,5),true,(108971/1000000)⟩⟩, .regular ⟨.polynomial 7,[69, 36, 0, 48, 13],⟨areaIndex (1,2,5),true,(115183/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[67, 37, 56, 0, 11],⟨areaIndex (0,2,5),true,(18871/125000)⟩⟩, .regular ⟨.polynomial 9,[6, 12, 68, 25, 57],⟨areaIndex (1,5,8),false,(2753/4000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 26, 58, 40, 10],⟨areaIndex (0,5,8),true,(61171/250000)⟩⟩, .regular ⟨.polynomial 11,[3, 28, 49, 42, 11],⟨areaIndex (1,5,7),true,(113911/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(113911/1000000)⟩, ⟨areaIndex (0,5,8),true,(61171/250000)⟩, ⟨areaIndex (1,5,8),false,(2753/4000)⟩,
   ⟨areaIndex (0,2,5),true,(18871/125000)⟩, ⟨areaIndex (1,2,5),true,(115183/1000000)⟩, ⟨areaIndex (0,2,5),true,(108971/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(25661/250000)⟩, ⟨areaIndex (2,8,9),false,(476709/1000000)⟩, ⟨areaIndex (2,7,9),false,(476709/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(508137/1000000)⟩, ⟨areaIndex (0,4,7),false,(508137/1000000)⟩, ⟨areaIndex (7,8,9),false,(248859/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[46, 35, 41, 39, 14],⟨areaIndex (4,5,9),true,(93731/1000000)⟩⟩, .regular ⟨.polynomial 13,[49, 29, 43, 36, 13],⟨areaIndex (3,5,8),true,(106619/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[67, 32, 60, 40, 12],⟨areaIndex (3,7,9),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 15,[62, 33, 61, 34, 14],⟨areaIndex (0,4,7),true,(69509/500000)⟩⟩,
   .regular ⟨.polynomial 16,[49, 33, 47, 34, 12],⟨areaIndex (4,5,7),true,(54429/500000)⟩⟩, .regular ⟨.polynomial 17,[11, 46, 65, 58, 20],⟨areaIndex (0,2,9),true,(227/1600)⟩⟩,
   .regular ⟨.polynomial 18,[12, 34, 63, 56, 22],⟨areaIndex (1,8,9),true,(230841/1000000)⟩⟩, .regular ⟨.polynomial 19,[1, 35, 64, 48, 23],⟨areaIndex (2,8,9),true,(117493/500000)⟩⟩,
   .regular ⟨.polynomial 20,[71, 7, 68, 44, 25],⟨areaIndex (3,5,9),true,(25761/250000)⟩⟩, .regular ⟨.polynomial 21,[70, 37, 66, 8, 25],⟨areaIndex (4,8,9),true,(25761/250000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 71, 51, 82, 63, 72, 25],⟨areaIndex (0,2,4),true,(36861/125000)⟩⟩, .regular ⟨.polynomial 23,[53, 69, 39, 79, 52, 70, 18],⟨areaIndex (0,5,7),true,(207963/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(207963/1000000)⟩, ⟨areaIndex (0,2,4),true,(36861/125000)⟩, ⟨areaIndex (4,8,9),true,(25761/250000)⟩,
   ⟨areaIndex (3,5,9),true,(25761/250000)⟩, ⟨areaIndex (2,8,9),true,(117493/500000)⟩, ⟨areaIndex (1,8,9),true,(230841/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(227/1600)⟩, ⟨areaIndex (4,5,7),true,(54429/500000)⟩, ⟨areaIndex (0,4,7),true,(69509/500000)⟩,
   ⟨areaIndex (3,7,9),true,(51063/500000)⟩, ⟨areaIndex (3,5,8),true,(106619/1000000)⟩, ⟨areaIndex (4,5,9),true,(93731/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[40, 82, 69, 12, 72, 61, 21],⟨areaIndex (1,7,9),true,(103291/500000)⟩⟩, .regular ⟨.polynomial 25,[56, 6, 42, 67, 54, 62, 15],⟨areaIndex (2,7,9),true,(162669/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[85, 0, 74, 69, 20, 57, 29],⟨areaIndex (0,2,7),true,(93223/1000000)⟩⟩, .regular ⟨.polynomial 27,[19, 45, 56, 66, 68, 10, 30],⟨areaIndex (2,4,7),true,(111599/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[20, 6, 66, 60, 69, 48, 28],⟨areaIndex (1,4,8),true,(50111/500000)⟩⟩, .regular ⟨.polynomial 29,[91, 8, 73, 77, 90, 58, 32],⟨areaIndex (0,2,3),true,(279777/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[91, 46, 82, 68, 87, 9, 34],⟨areaIndex (1,3,8),true,(33869/250000)⟩⟩, .regular ⟨.polynomial 31,[1, 47, 83, 60, 86, 10, 35],⟨areaIndex (2,3,8),true,(135559/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 48, 64, 80, 87, 19, 32],⟨areaIndex (0,4,8),true,(139173/1000000)⟩⟩, .regular ⟨.polynomial 33,[83, 48, 20, 80, 81, 52, 38],⟨areaIndex (5,7,8),true,(46531/500000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 81, 62],⟨areaIndex (0,2,8),true,(279223/1000000)⟩⟩, .regular ⟨.polynomial 35,[88, 81, 20],⟨areaIndex (0,3,9),true,(144063/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(144063/500000)⟩, ⟨areaIndex (0,2,8),true,(279223/1000000)⟩, ⟨areaIndex (5,7,8),true,(46531/500000)⟩,
   ⟨areaIndex (0,4,8),true,(139173/1000000)⟩, ⟨areaIndex (2,3,8),true,(135559/1000000)⟩, ⟨areaIndex (1,3,8),true,(33869/250000)⟩,
   ⟨areaIndex (0,2,3),true,(279777/1000000)⟩, ⟨areaIndex (1,4,8),true,(50111/500000)⟩, ⟨areaIndex (2,4,7),true,(111599/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(93223/1000000)⟩, ⟨areaIndex (2,7,9),true,(162669/1000000)⟩, ⟨areaIndex (1,7,9),true,(103291/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[25, 40, 52],⟨areaIndex (0,8,9),false,(542453/1000000)⟩⟩, .regular ⟨.polynomial 37,[76, 25, 20],⟨areaIndex (1,4,5),true,(315769/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 70, 63],⟨areaIndex (2,3,4),true,(321559/1000000)⟩⟩, .regular ⟨.polynomial 39,[11, 70, 22],⟨areaIndex (2,4,5),true,(313457/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[72, 20, 18],⟨areaIndex (2,4,9),true,(43103/100000)⟩⟩, .regular ⟨.polynomial 41,[72, 69, 7],⟨areaIndex (2,5,8),true,(139531/500000)⟩⟩,
   .regular ⟨.polynomial 42,[61, 20, 57],⟨areaIndex (4,7,9),true,(72261/250000)⟩⟩, .regular ⟨.polynomial 43,[9, 59, 58],⟨areaIndex (5,7,9),true,(139531/500000)⟩⟩,
   .support 44 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [101, 7] ⟨areaIndex (0,1,9),true,(65529/500000)⟩, .regular ⟨.polynomial 45,[72],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 45,[82],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 46,[8],⟨areaIndex (2,4,5),false,(678441/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(678441/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,1,9),true,(65529/500000)⟩, ⟨areaIndex (5,7,9),true,(139531/500000)⟩, ⟨areaIndex (4,7,9),true,(72261/250000)⟩,
   ⟨areaIndex (2,5,8),true,(139531/500000)⟩, ⟨areaIndex (2,4,9),true,(43103/100000)⟩, ⟨areaIndex (2,4,5),true,(313457/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(321559/1000000)⟩, ⟨areaIndex (1,4,5),true,(315769/1000000)⟩, ⟨areaIndex (0,8,9),false,(542453/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 46,[8],⟨areaIndex (2,3,4),false,(686543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[62, 88, 33, 107, 14, 91, 81],⟨areaIndex (2,7,8),true,(28741/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[61, 87, 97, 108, 100, 12, 70],⟨areaIndex (4,5,7),true,(60529/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[58, 1, 98, 24, 15, 86, 72],⟨areaIndex (3,7,9),true,(60553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[56, 8, 98, 28, 114, 44, 93],⟨areaIndex (1,2,7),true,(95343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,0,1, true⟩,[57, 69, 98, 42, 65, 63],⟨areaIndex (0,1,8),false,(552343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[58, 70, 99, 43, 116, 46, 95],⟨areaIndex (1,2,8),true,(100031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,5, false⟩,[59, 71, 100, 44, 114, 58],⟨areaIndex (1,5,8),false,(108539/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,9, false⟩,[60, 72, 101, 45, 11, 94],⟨areaIndex (1,8,9),true,(233843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,2,5, false⟩,[61, 73, 102, 46, 48, 57],⟨areaIndex (2,5,8),false,(474041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, true⟩,[21, 73, 104, 105, 25, 107],⟨areaIndex (0,4,7),true,(71421/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[3, 25, 96, 47, 71, 56],⟨areaIndex (0,5,7),false,(427877/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(427877/1000000)⟩, ⟨areaIndex (0,4,7),true,(71421/500000)⟩, ⟨areaIndex (2,5,8),false,(474041/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(233843/1000000)⟩, ⟨areaIndex (1,5,8),false,(108539/200000)⟩, ⟨areaIndex (1,2,8),true,(100031/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(552343/1000000)⟩, ⟨areaIndex (1,2,7),true,(95343/1000000)⟩, ⟨areaIndex (3,7,9),true,(60553/500000)⟩,
   ⟨areaIndex (4,5,7),true,(60529/500000)⟩, ⟨areaIndex (2,7,8),true,(28741/250000)⟩, ⟨areaIndex (2,3,4),false,(686543/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[4, 26, 97, 48, 101, 89, 40],⟨areaIndex (2,7,9),true,(112897/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[15, 47, 19, 29, 15],⟨areaIndex (3,5,8),false,(492379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 11, 93, 34, 13, 15],⟨areaIndex (3,4,7),false,(132459/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,7, true⟩,[64, 41, 43, 95, 10, 102, 38],⟨areaIndex (1,7,8),true,(53373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[6, 30, 14, 95, 126, 123, 121],⟨areaIndex (0,1,7),true,(12949/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[7, 31, 15, 96, 19, 3],⟨areaIndex (3,5,7),false,(605693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,5,8, false⟩,[8, 32, 16, 97, 8],⟨areaIndex (5,7,8),false,(266077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,1,5, true⟩,[67, 23, 6, 98, 59, 105],⟨areaIndex (1,5,7),true,(356/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,2,4, true⟩,[68, 24, 7, 99, 20, 27],⟨areaIndex (2,4,7),false,(333791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,5,9, false⟩,[69, 25, 8, 100, 69],⟨areaIndex (5,7,9),false,(105983/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,2, true⟩,[70, 86, 50, 28, 78, 76],⟨areaIndex (0,2,8),false,(81117/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[71, 87, 51, 29, 62, 119],⟨areaIndex (0,5,8),true,(48947/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(48947/200000)⟩, ⟨areaIndex (0,2,8),false,(81117/125000)⟩, ⟨areaIndex (5,7,9),false,(105983/200000)⟩,
   ⟨areaIndex (2,4,7),false,(333791/1000000)⟩, ⟨areaIndex (1,5,7),true,(356/3125)⟩, ⟨areaIndex (5,7,8),false,(266077/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(605693/1000000)⟩, ⟨areaIndex (0,1,7),true,(12949/100000)⟩, ⟨areaIndex (1,7,8),true,(53373/500000)⟩,
   ⟨areaIndex (3,4,7),false,(132459/250000)⟩, ⟨areaIndex (3,5,8),false,(492379/1000000)⟩, ⟨areaIndex (2,7,9),true,(112897/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,0,9, true⟩,[72, 88, 52, 30, 54, 76],⟨areaIndex (0,8,9),false,(478751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[73, 89, 53, 31, 34, 100, 97],⟨areaIndex (3,4,8),true,(23609/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[74, 90, 54, 32, 110, 53],⟨areaIndex (3,5,8),true,(13741/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,3,5, true⟩,[12, 94, 97, 1, 102, 9],⟨areaIndex (3,5,8),false,(18837/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,3,4, false⟩,[6, 91, 92, 42, 103, 102, 100],⟨areaIndex (3,4,8),true,(62821/500000)⟩⟩, .support 47 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (20164/15625)⟩ [57, 4] ⟨areaIndex (0,2,9),true,(14781/100000)⟩,
   .regular ⟨.polynomial 48,[14, 93],⟨areaIndex (1,5,9),true,(176649/250000)⟩⟩, .regular ⟨.polynomial 49,[29, 101],⟨areaIndex (2,3,5),true,(357407/500000)⟩⟩,
   .regular ⟨.polynomial 0,[30, 95],⟨areaIndex (2,5,9),true,(357407/500000)⟩⟩, .regular ⟨.polynomial 0,[81, 31],⟨areaIndex (7,8,9),false,(45379/200000)⟩⟩,
   .regular ⟨.polynomial 50,[17, 23, 121],⟨areaIndex (0,1,4),true,(91333/250000)⟩⟩, .regular ⟨.polynomial 51,[18, 130, 19],⟨areaIndex (0,1,8),true,(82309/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(82309/250000)⟩, ⟨areaIndex (0,1,4),true,(91333/250000)⟩, ⟨areaIndex (7,8,9),false,(45379/200000)⟩,
   ⟨areaIndex (2,5,9),true,(357407/500000)⟩, ⟨areaIndex (2,3,5),true,(357407/500000)⟩, ⟨areaIndex (1,5,9),true,(176649/250000)⟩,
   ⟨areaIndex (0,2,9),true,(14781/100000)⟩, ⟨areaIndex (3,4,8),true,(62821/500000)⟩, ⟨areaIndex (3,5,8),false,(18837/50000)⟩,
   ⟨areaIndex (3,5,8),true,(13741/125000)⟩, ⟨areaIndex (3,4,8),true,(23609/200000)⟩, ⟨areaIndex (0,8,9),false,(478751/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 52,[136, 51, 7],⟨areaIndex (0,3,4),true,(71563/200000)⟩⟩, .regular ⟨.polynomial 53,[137, 13, 10],⟨areaIndex (0,3,5),true,(447663/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[139, 132, 34],⟨areaIndex (0,3,9),true,(153553/500000)⟩⟩, .regular ⟨.polynomial 55,[56, 58, 10],⟨areaIndex (1,3,4),true,(18067/50000)⟩⟩,
   .regular ⟨.polynomial 56,[127, 20, 37],⟨areaIndex (1,4,5),true,(163989/500000)⟩⟩, .regular ⟨.polynomial 57,[60, 32, 67],⟨areaIndex (1,4,9),true,(437109/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[22, 26, 56],⟨areaIndex (1,5,8),true,(4902/15625)⟩⟩, .regular ⟨.polynomial 58,[35, 27, 57],⟨areaIndex (1,5,7),false,(342887/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[64, 123, 41],⟨areaIndex (2,4,5),true,(325657/1000000)⟩⟩, .regular ⟨.polynomial 60,[124, 43, 59],⟨areaIndex (2,5,8),true,(150513/500000)⟩⟩,
   .regular ⟨.polynomial 4,[94, 0, 110],⟨areaIndex (2,8,9),false,(454683/1000000)⟩⟩, .regular ⟨.polynomial 61,[18, 117, 114],⟨areaIndex (3,4,7),true,(155821/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(155821/500000)⟩, ⟨areaIndex (2,8,9),false,(454683/1000000)⟩, ⟨areaIndex (2,5,8),true,(150513/500000)⟩,
   ⟨areaIndex (2,4,5),true,(325657/1000000)⟩, ⟨areaIndex (1,5,7),false,(342887/1000000)⟩, ⟨areaIndex (1,5,8),true,(4902/15625)⟩,
   ⟨areaIndex (1,4,9),true,(437109/1000000)⟩, ⟨areaIndex (1,4,5),true,(163989/500000)⟩, ⟨areaIndex (1,3,4),true,(18067/50000)⟩,
   ⟨areaIndex (0,3,9),true,(153553/500000)⟩, ⟨areaIndex (0,3,5),true,(447663/1000000)⟩, ⟨areaIndex (0,3,4),true,(71563/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 62,[21, 118, 62],⟨areaIndex (3,5,7),true,(29599/100000)⟩⟩, .regular ⟨.polynomial 5,[159, 146, 14, 19, 106],⟨areaIndex (0,1,9),true,(26893/200000)⟩⟩,
   .regular ⟨.polynomial 63,[65, 144, 147, 145, 25],⟨areaIndex (0,4,7),true,(20231/125000)⟩⟩, .regular ⟨.polynomial 7,[161, 18, 90, 140, 105],⟨areaIndex (1,2,5),true,(124193/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[20, 124, 135, 127, 51],⟨areaIndex (3,5,9),true,(109427/1000000)⟩⟩, .regular ⟨.polynomial 8,[160, 20, 149, 1, 104],⟨areaIndex (0,2,5),true,(39881/250000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 118, 150, 8, 102],⟨areaIndex (0,5,8),true,(263633/1000000)⟩⟩, .regular ⟨.polynomial 11,[3, 59, 24, 134, 103],⟨areaIndex (1,5,7),true,(118263/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[11, 3, 23, 131, 58],⟨areaIndex (4,5,9),true,(112583/1000000)⟩⟩, .regular ⟨.polynomial 13,[25, 121, 11, 4, 105],⟨areaIndex (3,5,8),true,(5857/50000)⟩⟩,
   .regular ⟨.polynomial 65,[153, 45, 152, 56, 24],⟨areaIndex (0,2,7),true,(13967/100000)⟩⟩, .regular ⟨.polynomial 66,[16, 129, 43, 1, 40],⟨areaIndex (1,3,8),true,(156649/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(156649/1000000)⟩, ⟨areaIndex (0,2,7),true,(13967/100000)⟩, ⟨areaIndex (3,5,8),true,(5857/50000)⟩,
   ⟨areaIndex (4,5,9),true,(112583/1000000)⟩, ⟨areaIndex (1,5,7),true,(118263/1000000)⟩, ⟨areaIndex (0,5,8),true,(263633/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(39881/250000)⟩, ⟨areaIndex (3,5,9),true,(109427/1000000)⟩, ⟨areaIndex (1,2,5),true,(124193/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(20231/125000)⟩, ⟨areaIndex (0,1,9),true,(26893/200000)⟩, ⟨areaIndex (3,5,7),true,(29599/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 17,[10, 27, 156, 149, 111],⟨areaIndex (0,2,9),true,(1343/8000)⟩⟩, .regular ⟨.polynomial 20,[22, 4, 157, 133, 114],⟨areaIndex (3,5,9),true,(22523/200000)⟩⟩,
   .regular ⟨.polynomial 21,[159, 126, 155, 5, 114],⟨areaIndex (4,8,9),true,(5451/50000)⟩⟩, .regular ⟨.polynomial 67,[22, 164, 7, 26, 150, 25, 125],⟨areaIndex (4,5,7),true,(28111/200000)⟩⟩,
   .regular ⟨.polynomial 68,[8, 164, 48, 26, 21, 165, 126],⟨areaIndex (5,7,8),true,(13503/125000)⟩⟩, .regular ⟨.polynomial 69,[22, 159, 129, 48, 34, 160, 53],⟨areaIndex (1,8,9),true,(124957/500000)⟩⟩,
   .regular ⟨.polynomial 23,[20, 160, 130, 7, 33, 161, 54],⟨areaIndex (2,8,9),true,(15697/62500)⟩⟩, .regular ⟨.polynomial 23,[21, 161, 131, 8, 34, 162, 20],⟨areaIndex (0,5,7),true,(47269/200000)⟩⟩,
   .regular ⟨.polynomial 70,[169, 26, 162, 28, 29, 155, 129],⟨areaIndex (3,7,9),true,(32599/250000)⟩⟩, .regular ⟨.polynomial 71,[164, 27, 162, 156, 163, 88, 130],⟨areaIndex (7,8,9),true,(96283/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[38, 54, 21, 63, 149, 10, 62],⟨areaIndex (2,3,7),true,(222003/1000000)⟩⟩, .regular ⟨.polynomial 73,[141, 19, 55, 39, 11, 150, 61],⟨areaIndex (1,3,7),true,(216061/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(216061/1000000)⟩, ⟨areaIndex (2,3,7),true,(222003/1000000)⟩, ⟨areaIndex (7,8,9),true,(96283/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(32599/250000)⟩, ⟨areaIndex (0,5,7),true,(47269/200000)⟩, ⟨areaIndex (2,8,9),true,(15697/62500)⟩,
   ⟨areaIndex (1,8,9),true,(124957/500000)⟩, ⟨areaIndex (5,7,8),true,(13503/125000)⟩, ⟨areaIndex (4,5,7),true,(28111/200000)⟩,
   ⟨areaIndex (4,8,9),true,(5451/50000)⟩, ⟨areaIndex (3,5,9),true,(22523/200000)⟩, ⟨areaIndex (0,2,9),true,(1343/8000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 74,[56, 39, 2, 20, 6, 151, 62],⟨areaIndex (1,7,9),true,(117609/500000)⟩⟩, .regular ⟨.polynomial 75,[183, 78, 162, 22, 12, 160, 52],⟨areaIndex (0,1,9),true,(172399/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[22, 79, 41, 161, 163, 10, 125],⟨areaIndex (2,4,7),true,(15079/125000)⟩⟩, .regular ⟨.polynomial 28,[23, 12, 44, 155, 164, 143, 123],⟨areaIndex (1,4,8),true,(103571/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[186, 80, 165, 8, 2, 155, 32],⟨areaIndex (0,2,9),true,(186551/1000000)⟩⟩, .regular ⟨.polynomial 77,[26, 141, 144, 173, 172, 20, 55],⟨areaIndex (0,4,8),true,(169959/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[6, 142, 148, 47, 62, 16, 56],⟨areaIndex (1,3,8),true,(184611/1000000)⟩⟩, .regular ⟨.polynomial 79,[8, 143, 149, 46, 77, 17, 57],⟨areaIndex (2,3,8),true,(94421/500000)⟩⟩,
   .regular ⟨.polynomial 80,[18, 78, 47, 150, 163, 15, 82],⟨areaIndex (7,8,9),true,(24661/250000)⟩⟩, .regular ⟨.polynomial 34,[22, 176, 79],⟨areaIndex (0,2,8),true,(173817/500000)⟩⟩,
   .regular ⟨.polynomial 35,[183, 176, 13],⟨areaIndex (0,3,9),true,(79099/250000)⟩⟩, .regular ⟨.polynomial 81,[178, 177, 2],⟨areaIndex (0,8,9),true,(71161/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(71161/250000)⟩, ⟨areaIndex (0,3,9),true,(79099/250000)⟩, ⟨areaIndex (0,2,8),true,(173817/500000)⟩,
   ⟨areaIndex (7,8,9),true,(24661/250000)⟩, ⟨areaIndex (2,3,8),true,(94421/500000)⟩, ⟨areaIndex (1,3,8),true,(184611/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(169959/1000000)⟩, ⟨areaIndex (0,2,9),true,(186551/1000000)⟩, ⟨areaIndex (1,4,8),true,(103571/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(15079/125000)⟩, ⟨areaIndex (0,1,9),true,(172399/1000000)⟩, ⟨areaIndex (1,7,9),true,(117609/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 38,[4, 164, 55],⟨areaIndex (2,3,4),true,(101871/250000)⟩⟩, .regular ⟨.polynomial 39,[10, 164, 21],⟨areaIndex (2,4,5),true,(354187/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[166, 19, 23],⟨areaIndex (2,4,9),true,(113293/250000)⟩⟩, .regular ⟨.polynomial 41,[77, 85, 22],⟨areaIndex (2,5,7),false,(251053/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[167, 86, 23],⟨areaIndex (2,5,8),true,(78997/250000)⟩⟩, .regular ⟨.polynomial 82,[0, 137, 153],⟨areaIndex (2,8,9),false,(439721/1000000)⟩⟩,
   .support 83 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [22, 2] ⟨areaIndex (0,2,5),true,(178343/1000000)⟩, .support 44 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [55, 66] ⟨areaIndex (0,1,9),true,(175157/1000000)⟩,
   .regular ⟨.polynomial 45,[60],⟨areaIndex (3,4,5),false,(142593/500000)⟩⟩, .regular ⟨.polynomial 46,[8],⟨areaIndex (2,4,5),false,(148129/250000)⟩⟩,
   .regular ⟨.polynomial 46,[8],⟨areaIndex (2,3,4),false,(645813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[156, 182, 44, 78, 13, 88, 175],⟨areaIndex (2,7,8),true,(31119/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(31119/250000)⟩, ⟨areaIndex (2,3,4),false,(645813/1000000)⟩, ⟨areaIndex (2,4,5),false,(148129/250000)⟩,
   ⟨areaIndex (3,4,5),false,(142593/500000)⟩, ⟨areaIndex (0,1,9),true,(175157/1000000)⟩, ⟨areaIndex (0,2,5),true,(178343/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(439721/1000000)⟩, ⟨areaIndex (2,5,8),true,(78997/250000)⟩, ⟨areaIndex (2,5,7),false,(251053/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(113293/250000)⟩, ⟨areaIndex (2,4,5),true,(354187/1000000)⟩, ⟨areaIndex (2,3,4),true,(101871/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,0,2, true⟩,[90, 80, 191, 79, 206, 73],⟨areaIndex (0,2,7),false,(1993/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[91, 81, 192, 80, 14, 185, 166],⟨areaIndex (3,7,9),true,(136173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,5,9, true⟩,[92, 82, 193, 81, 194, 67, 162],⟨areaIndex (5,7,9),true,(156231/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[151, 0, 193, 31, 209, 47, 188],⟨areaIndex (1,2,7),true,(12037/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,0,1, true⟩,[152, 164, 16, 45, 160, 158],⟨areaIndex (0,1,8),false,(110273/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,0,5, false⟩,[153, 165, 17, 46, 153],⟨areaIndex (0,5,8),false,(502493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[154, 166, 18, 47, 212, 50, 191],⟨areaIndex (1,2,8),true,(6443/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,5, false⟩,[155, 167, 19, 48, 210, 154],⟨areaIndex (1,5,8),false,(268279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,2,5, false⟩,[156, 168, 20, 49, 13, 152],⟨areaIndex (2,5,8),false,(232853/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,9, true⟩,[157, 169, 21, 50, 202, 48],⟨areaIndex (4,8,9),true,(54871/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, true⟩,[81, 25, 200, 201, 28, 203],⟨areaIndex (0,4,7),true,(41957/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[3, 42, 91, 51, 167, 5],⟨areaIndex (0,5,7),false,(412199/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(412199/1000000)⟩, ⟨areaIndex (0,4,7),true,(41957/250000)⟩, ⟨areaIndex (4,8,9),true,(54871/500000)⟩,
   ⟨areaIndex (2,5,8),false,(232853/500000)⟩, ⟨areaIndex (1,5,8),false,(268279/500000)⟩, ⟨areaIndex (1,2,8),true,(6443/62500)⟩,
   ⟨areaIndex (0,5,8),false,(502493/1000000)⟩, ⟨areaIndex (0,1,8),false,(110273/200000)⟩, ⟨areaIndex (1,2,7),true,(12037/125000)⟩,
   ⟨areaIndex (5,7,9),true,(156231/500000)⟩, ⟨areaIndex (3,7,9),true,(136173/1000000)⟩, ⟨areaIndex (0,2,7),false,(1993/5000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[4, 43, 92, 52, 197, 75, 41],⟨areaIndex (2,7,9),true,(50313/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[14, 80, 189, 29, 9, 37, 196],⟨areaIndex (1,7,8),true,(55681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[16, 46, 189, 35, 15, 17],⟨areaIndex (3,4,7),false,(471027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[6, 46, 15, 190, 221, 218, 75],⟨areaIndex (0,1,7),true,(5607/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[7, 47, 16, 191, 114, 84],⟨areaIndex (3,5,7),false,(279341/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,8,9, false⟩,[8, 48, 17, 192, 23, 177],⟨areaIndex (7,8,9),false,(209523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,1,5, true⟩,[162, 15, 5, 193, 62, 83],⟨areaIndex (1,5,7),true,(2463/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,4, true⟩,[163, 16, 6, 194, 21, 28],⟨areaIndex (2,4,7),false,(25979/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,2,9, true⟩,[164, 17, 7, 195, 164],⟨areaIndex (2,7,9),false,(443247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,5, false⟩,[165, 18, 8, 196, 31, 60],⟨areaIndex (4,5,7),true,(71367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,5,9, false⟩,[166, 19, 9, 197, 166],⟨areaIndex (5,7,9),false,(31509/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[167, 183, 52, 30, 28, 215],⟨areaIndex (0,5,8),true,(277929/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(277929/1000000)⟩, ⟨areaIndex (5,7,9),false,(31509/62500)⟩, ⟨areaIndex (4,5,7),true,(71367/500000)⟩,
   ⟨areaIndex (2,7,9),false,(443247/1000000)⟩, ⟨areaIndex (2,4,7),false,(25979/100000)⟩, ⟨areaIndex (1,5,7),true,(2463/20000)⟩,
   ⟨areaIndex (7,8,9),false,(209523/1000000)⟩, ⟨areaIndex (3,5,7),false,(279341/500000)⟩, ⟨areaIndex (0,1,7),true,(5607/40000)⟩,
   ⟨areaIndex (3,4,7),false,(471027/1000000)⟩, ⟨areaIndex (1,7,8),true,(55681/500000)⟩, ⟨areaIndex (2,7,9),true,(50313/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,0,9, true⟩,[168, 184, 53, 31, 43, 172],⟨areaIndex (0,8,9),false,(217781/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[169, 185, 54, 32, 36, 196, 193],⟨areaIndex (3,4,8),true,(6373/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[170, 186, 55, 33, 90, 60],⟨areaIndex (3,5,8),true,(1879/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,3,5, true⟩,[12, 190, 193, 1, 198, 10],⟨areaIndex (3,5,8),false,(319707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,3,4, false⟩,[5, 43, 188, 59, 199, 76, 196],⟨areaIndex (3,4,8),true,(133333/1000000)⟩⟩, .regular ⟨.polynomial 84,[220, 60],⟨areaIndex (0,5,9),true,(353937/500000)⟩⟩,
   .regular ⟨.polynomial 48,[16, 45],⟨areaIndex (1,5,9),true,(89607/125000)⟩⟩, .regular ⟨.polynomial 49,[31, 197],⟨areaIndex (2,3,5),true,(362163/500000)⟩⟩,
   .regular ⟨.polynomial 0,[32, 47],⟨areaIndex (2,5,9),true,(72997/100000)⟩⟩, .regular ⟨.polynomial 51,[17, 224, 19],⟨areaIndex (0,1,8),true,(344537/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[71, 23, 55],⟨areaIndex (0,2,4),true,(42813/100000)⟩⟩, .regular ⟨.polynomial 52,[231, 53, 6],⟨areaIndex (0,3,4),true,(99073/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(99073/250000)⟩, ⟨areaIndex (0,2,4),true,(42813/100000)⟩, ⟨areaIndex (0,1,8),true,(344537/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(72997/100000)⟩, ⟨areaIndex (2,3,5),true,(362163/500000)⟩, ⟨areaIndex (1,5,9),true,(89607/125000)⟩,
   ⟨areaIndex (0,5,9),true,(353937/500000)⟩, ⟨areaIndex (3,4,8),true,(133333/1000000)⟩, ⟨areaIndex (3,5,8),false,(319707/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(1879/15625)⟩, ⟨areaIndex (3,4,8),true,(6373/50000)⟩, ⟨areaIndex (0,8,9),false,(217781/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 53,[232, 12, 9],⟨areaIndex (0,3,5),true,(98237/200000)⟩⟩, .regular ⟨.polynomial 54,[234, 227, 35],⟨areaIndex (0,3,9),true,(322173/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[55, 58, 9],⟨areaIndex (1,3,4),true,(84303/200000)⟩⟩, .regular ⟨.polynomial 56,[222, 20, 17],⟨areaIndex (1,4,5),true,(89721/250000)⟩⟩,
   .regular ⟨.polynomial 58,[21, 26, 71],⟨areaIndex (1,5,8),true,(42817/125000)⟩⟩, .regular ⟨.polynomial 58,[33, 27, 72],⟨areaIndex (1,5,7),false,(79293/250000)⟩⟩,
   .regular ⟨.polynomial 59,[63, 217, 20],⟨areaIndex (2,4,5),true,(178183/500000)⟩⟩, .regular ⟨.polynomial 86,[219, 72, 33],⟨areaIndex (2,4,9),true,(226947/500000)⟩⟩,
   .regular ⟨.polynomial 60,[219, 44, 75],⟨areaIndex (2,5,8),true,(651/2000)⟩⟩, .regular ⟨.polynomial 4,[189, 0, 205],⟨areaIndex (2,8,9),false,(430209/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[17, 212, 209],⟨areaIndex (3,4,7),true,(319333/1000000)⟩⟩, .regular ⟨.polynomial 62,[20, 213, 78],⟨areaIndex (3,5,7),true,(1004/3125)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(1004/3125)⟩, ⟨areaIndex (3,4,7),true,(319333/1000000)⟩, ⟨areaIndex (2,8,9),false,(430209/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(651/2000)⟩, ⟨areaIndex (2,4,9),true,(226947/500000)⟩, ⟨areaIndex (2,4,5),true,(178183/500000)⟩,
   ⟨areaIndex (1,5,7),false,(79293/250000)⟩, ⟨areaIndex (1,5,8),true,(42817/125000)⟩, ⟨areaIndex (1,4,5),true,(89721/250000)⟩,
   ⟨areaIndex (1,3,4),true,(84303/200000)⟩, ⟨areaIndex (0,3,9),true,(322173/1000000)⟩, ⟨areaIndex (0,3,5),true,(98237/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 87,[211, 38, 63],⟨areaIndex (4,7,9),true,(150693/500000)⟩⟩, .regular ⟨.polynomial 63,[67, 239, 242, 240, 24],⟨areaIndex (0,4,7),true,(18447/100000)⟩⟩,
   .regular ⟨.polynomial 88,[256, 6, 15, 235, 200],⟨areaIndex (1,2,4),true,(126523/1000000)⟩⟩, .regular ⟨.polynomial 7,[257, 18, 56, 236, 201],⟨areaIndex (1,2,5),true,(65147/500000)⟩⟩,
   .regular ⟨.polynomial 64,[20, 220, 231, 223, 53],⟨areaIndex (3,5,9),true,(58849/500000)⟩⟩, .regular ⟨.polynomial 11,[1, 50, 22, 228, 197],⟨areaIndex (1,5,7),true,(126521/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[11, 1, 21, 225, 152],⟨areaIndex (4,5,9),true,(30273/250000)⟩⟩, .regular ⟨.polynomial 13,[23, 215, 10, 2, 199],⟨areaIndex (3,5,8),true,(12451/100000)⟩⟩,
   .regular ⟨.polynomial 89,[247, 79, 246, 42, 38],⟨areaIndex (0,1,7),true,(76917/500000)⟩⟩, .regular ⟨.polynomial 65,[248, 44, 247, 57, 39],⟨areaIndex (0,2,7),true,(166911/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[255, 55, 248, 10, 46],⟨areaIndex (3,7,9),true,(17873/125000)⟩⟩, .regular ⟨.polynomial 17,[63, 26, 29, 244, 206],⟨areaIndex (0,2,9),true,(202391/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(202391/1000000)⟩, ⟨areaIndex (3,7,9),true,(17873/125000)⟩, ⟨areaIndex (0,2,7),true,(166911/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(76917/500000)⟩, ⟨areaIndex (3,5,8),true,(12451/100000)⟩, ⟨areaIndex (4,5,9),true,(30273/250000)⟩,
   ⟨areaIndex (1,5,7),true,(126521/1000000)⟩, ⟨areaIndex (3,5,9),true,(58849/500000)⟩, ⟨areaIndex (1,2,5),true,(65147/500000)⟩,
   ⟨areaIndex (1,2,4),true,(126523/1000000)⟩, ⟨areaIndex (0,4,7),true,(18447/100000)⟩, ⟨areaIndex (4,7,9),true,(150693/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 20,[22, 5, 30, 228, 209],⟨areaIndex (3,5,9),true,(119123/1000000)⟩⟩, .regular ⟨.polynomial 21,[254, 221, 73, 6, 209],⟨areaIndex (4,8,9),true,(112493/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[22, 259, 8, 26, 245, 25, 220],⟨areaIndex (4,5,7),true,(158663/1000000)⟩⟩, .regular ⟨.polynomial 69,[22, 253, 223, 6, 32, 254, 51],⟨areaIndex (1,8,9),true,(273727/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[19, 254, 224, 6, 31, 255, 52],⟨areaIndex (2,8,9),true,(17237/62500)⟩⟩, .regular ⟨.polynomial 23,[20, 255, 225, 7, 32, 256, 19],⟨areaIndex (0,5,7),true,(132123/500000)⟩⟩,
   .regular ⟨.polynomial 72,[34, 52, 18, 59, 241, 83, 58],⟨areaIndex (2,3,7),true,(122029/500000)⟩⟩, .regular ⟨.polynomial 91,[19, 243, 233, 24, 11, 88, 68],⟨areaIndex (5,7,8),true,(120841/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[234, 24, 233, 89, 9, 244, 69],⟨areaIndex (7,8,9),true,(25831/250000)⟩⟩, .regular ⟨.polynomial 93,[30, 244, 22, 17, 252, 37, 71],⟨areaIndex (1,3,7),true,(250069/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[56, 37, 1, 18, 6, 245, 61],⟨areaIndex (1,7,9),true,(64531/250000)⟩⟩, .regular ⟨.polynomial 94,[231, 13, 83, 246, 41, 71, 50],⟨areaIndex (0,5,8),true,(293533/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(293533/1000000)⟩, ⟨areaIndex (1,7,9),true,(64531/250000)⟩, ⟨areaIndex (1,3,7),true,(250069/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(25831/250000)⟩, ⟨areaIndex (5,7,8),true,(120841/1000000)⟩, ⟨areaIndex (2,3,7),true,(122029/500000)⟩,
   ⟨areaIndex (0,5,7),true,(132123/500000)⟩, ⟨areaIndex (2,8,9),true,(17237/62500)⟩, ⟨areaIndex (1,8,9),true,(273727/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(158663/1000000)⟩, ⟨areaIndex (4,8,9),true,(112493/1000000)⟩, ⟨areaIndex (3,5,9),true,(119123/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 75,[278, 23, 257, 22, 12, 255, 52],⟨areaIndex (0,1,9),true,(246379/1000000)⟩⟩, .regular ⟨.polynomial 27,[21, 24, 40, 256, 258, 10, 220],⟨areaIndex (2,4,7),true,(127387/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[280, 71, 259, 8, 1, 249, 32],⟨areaIndex (0,2,9),true,(120671/500000)⟩⟩, .regular ⟨.polynomial 77,[25, 235, 238, 45, 266, 20, 52],⟨areaIndex (0,4,8),true,(186949/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[25, 236, 252, 45, 69, 21, 220],⟨areaIndex (1,4,8),true,(26781/250000)⟩⟩, .regular ⟨.polynomial 78,[7, 237, 243, 46, 63, 16, 54],⟨areaIndex (1,3,8),true,(204683/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[11, 238, 244, 45, 78, 17, 55],⟨areaIndex (2,3,8),true,(52273/250000)⟩⟩, .regular ⟨.polynomial 80,[18, 79, 46, 245, 258, 11, 177],⟨areaIndex (7,8,9),true,(51793/500000)⟩⟩,
   .regular ⟨.polynomial 96,[46, 8, 72],⟨areaIndex (0,1,5),true,(12689/125000)⟩⟩, .regular ⟨.polynomial 97,[80, 69, 256],⟨areaIndex (0,2,5),false,(717799/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[24, 273, 82],⟨areaIndex (0,2,8),true,(384387/1000000)⟩⟩, .regular ⟨.polynomial 35,[280, 273, 24],⟨areaIndex (0,3,9),true,(41123/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(41123/125000)⟩, ⟨areaIndex (0,2,8),true,(384387/1000000)⟩, ⟨areaIndex (0,2,5),false,(717799/1000000)⟩,
   ⟨areaIndex (0,1,5),true,(12689/125000)⟩, ⟨areaIndex (7,8,9),true,(51793/500000)⟩, ⟨areaIndex (2,3,8),true,(52273/250000)⟩,
   ⟨areaIndex (1,3,8),true,(204683/1000000)⟩, ⟨areaIndex (1,4,8),true,(26781/250000)⟩, ⟨areaIndex (0,4,8),true,(186949/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(120671/500000)⟩, ⟨areaIndex (2,4,7),true,(127387/1000000)⟩, ⟨areaIndex (0,1,9),true,(246379/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 81,[275, 274, 4],⟨areaIndex (0,8,9),true,(144793/500000)⟩⟩, .regular ⟨.polynomial 98,[31, 71, 17],⟨areaIndex (1,5,8),true,(89681/250000)⟩⟩,
   .regular ⟨.polynomial 99,[0, 22, 246],⟨areaIndex (1,5,9),true,(725451/1000000)⟩⟩, .regular ⟨.polynomial 38,[8, 263, 58],⟨areaIndex (2,3,4),true,(17417/40000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 263, 25],⟨areaIndex (2,4,5),true,(7581/20000)⟩⟩, .regular ⟨.polynomial 40,[265, 24, 27],⟨areaIndex (2,4,9),true,(96257/200000)⟩⟩,
   .regular ⟨.polynomial 41,[81, 90, 22],⟨areaIndex (2,5,7),false,(220389/1000000)⟩⟩, .regular ⟨.polynomial 41,[266, 91, 23],⟨areaIndex (2,5,8),true,(338317/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[0, 236, 252],⟨areaIndex (2,8,9),false,(26087/62500)⟩⟩, .regular ⟨.polynomial 82,[1, 237, 28],⟨areaIndex (5,8,9),false,(1173/5000)⟩⟩,
   .support 83 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [28, 3] ⟨areaIndex (0,2,5),true,(103659/500000)⟩, .support 100 ⟨areaIndex (0,5,7), areaIndex (0,1,5), areaIndex (1,5,7), (1023/1000)⟩ [29, 251] ⟨areaIndex (1,5,7),true,(26029/200000)⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(26029/200000)⟩, ⟨areaIndex (0,2,5),true,(103659/500000)⟩, ⟨areaIndex (5,8,9),false,(1173/5000)⟩,
   ⟨areaIndex (2,8,9),false,(26087/62500)⟩, ⟨areaIndex (2,5,8),true,(338317/1000000)⟩, ⟨areaIndex (2,5,7),false,(220389/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(96257/200000)⟩, ⟨areaIndex (2,4,5),true,(7581/20000)⟩, ⟨areaIndex (2,3,4),true,(17417/40000)⟩,
   ⟨areaIndex (1,5,9),true,(725451/1000000)⟩, ⟨areaIndex (1,5,8),true,(89681/250000)⟩, ⟨areaIndex (0,8,9),true,(144793/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 45,[64],⟨areaIndex (3,4,5),false,(137837/500000)⟩⟩, .regular ⟨.polynomial 46,[9],⟨areaIndex (2,4,5),false,(22583/40000)⟩⟩,
   .regular ⟨.polynomial 46,[9],⟨areaIndex (2,3,4),false,(12419/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[256, 282, 49, 42, 16, 92, 275],⟨areaIndex (2,7,8),true,(2027/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,5,9, true⟩,[95, 86, 291, 43, 70, 13, 260],⟨areaIndex (5,7,9),true,(161933/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,8,9, true⟩,[96, 87, 292, 44, 16, 37],⟨areaIndex (7,8,9),true,(104659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[250, 1, 292, 36, 308, 50, 287],⟨areaIndex (1,2,7),true,(4847/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,0,1, true⟩,[251, 263, 18, 31, 259, 257],⟨areaIndex (0,1,8),false,(550509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,0,5, false⟩,[252, 264, 19, 32, 252],⟨areaIndex (0,5,8),false,(497551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[253, 265, 20, 33, 311, 53, 290],⟨areaIndex (1,2,8),true,(10527/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,5, false⟩,[254, 266, 21, 34, 25, 253],⟨areaIndex (1,5,8),false,(106057/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,2,5, false⟩,[255, 267, 22, 35, 12, 251],⟨areaIndex (2,5,8),false,(228939/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(228939/500000)⟩, ⟨areaIndex (1,5,8),false,(106057/200000)⟩, ⟨areaIndex (1,2,8),true,(10527/100000)⟩,
   ⟨areaIndex (0,5,8),false,(497551/1000000)⟩, ⟨areaIndex (0,1,8),false,(550509/1000000)⟩, ⟨areaIndex (1,2,7),true,(4847/50000)⟩,
   ⟨areaIndex (7,8,9),true,(104659/1000000)⟩, ⟨areaIndex (5,7,9),true,(161933/500000)⟩, ⟨areaIndex (2,7,8),true,(2027/15625)⟩,
   ⟨areaIndex (2,3,4),false,(12419/20000)⟩, ⟨areaIndex (2,4,5),false,(22583/40000)⟩, ⟨areaIndex (3,4,5),false,(137837/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,4,9, true⟩,[256, 268, 23, 36, 301, 53],⟨areaIndex (4,8,9),true,(113173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, true⟩,[84, 7, 299, 300, 33, 302],⟨areaIndex (0,4,7),true,(188097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[3, 42, 96, 14, 266, 5],⟨areaIndex (0,5,7),false,(404829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[4, 43, 97, 15, 296, 78, 46],⟨areaIndex (2,7,9),true,(271627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[13, 83, 288, 33, 9, 42, 295],⟨areaIndex (1,7,8),true,(11737/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[15, 50, 288, 39, 14, 16],⟨areaIndex (3,4,7),false,(220379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[16, 51, 289, 40, 16],⟨areaIndex (4,5,7),false,(86047/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,5, false⟩,[7, 47, 15, 290, 7],⟨areaIndex (2,5,7),false,(207309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[8, 48, 16, 291, 214, 88],⟨areaIndex (3,5,7),false,(26537/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,5,8, false⟩,[9, 49, 17, 292, 9],⟨areaIndex (5,7,8),false,(4703/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,5,9, false⟩,[10, 50, 18, 293, 262, 24],⟨areaIndex (5,7,9),false,(483517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,8,9, false⟩,[11, 51, 19, 294, 26, 279],⟨areaIndex (7,8,9),false,(188009/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (7,8,9),false,(188009/1000000)⟩, ⟨areaIndex (5,7,9),false,(483517/1000000)⟩, ⟨areaIndex (5,7,8),false,(4703/20000)⟩,
   ⟨areaIndex (3,5,7),false,(26537/50000)⟩, ⟨areaIndex (2,5,7),false,(207309/1000000)⟩, ⟨areaIndex (4,5,7),false,(86047/250000)⟩,
   ⟨areaIndex (3,4,7),false,(220379/500000)⟩, ⟨areaIndex (1,7,8),true,(11737/100000)⟩, ⟨areaIndex (2,7,9),true,(271627/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(404829/1000000)⟩, ⟨areaIndex (0,4,7),true,(188097/1000000)⟩, ⟨areaIndex (4,8,9),true,(113173/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,2,4, true⟩,[264, 19, 8, 295, 22, 30],⟨areaIndex (2,4,7),false,(234531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,2, true⟩,[265, 281, 56, 29, 39, 271],⟨areaIndex (0,2,8),false,(12229/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[266, 282, 57, 30, 27, 92],⟨areaIndex (0,5,8),true,(152447/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,9, true⟩,[267, 283, 58, 31, 48, 271],⟨areaIndex (0,8,9),false,(406403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[268, 284, 59, 32, 92, 63],⟨areaIndex (3,5,8),true,(25371/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,3,5, true⟩,[11, 288, 291, 96, 296, 8],⟨areaIndex (3,5,8),false,(57429/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,3,4, false⟩,[7, 24, 286, 58, 297, 79, 294],⟨areaIndex (3,4,8),true,(136533/1000000)⟩⟩, .support 101 ⟨areaIndex (0,4,5), areaIndex (0,5,7), areaIndex (4,5,7), (20164/15625)⟩ [12, 16] ⟨areaIndex (0,4,5),false,(501513/1000000)⟩,
   .regular ⟨.polynomial 84,[319, 60],⟨areaIndex (0,5,9),true,(720691/1000000)⟩⟩, .regular ⟨.polynomial 49,[29, 295],⟨areaIndex (2,3,5),true,(364789/500000)⟩⟩,
   .regular ⟨.polynomial 0,[30, 28],⟨areaIndex (2,5,9),true,(741237/1000000)⟩⟩, .regular ⟨.polynomial 85,[73, 21, 57],⟨areaIndex (0,2,4),true,(96479/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(96479/200000)⟩, ⟨areaIndex (2,5,9),true,(741237/1000000)⟩, ⟨areaIndex (2,3,5),true,(364789/500000)⟩,
   ⟨areaIndex (0,5,9),true,(720691/1000000)⟩, ⟨areaIndex (0,4,5),false,(501513/1000000)⟩, ⟨areaIndex (3,4,8),true,(136533/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(57429/200000)⟩, ⟨areaIndex (3,5,8),true,(25371/200000)⟩, ⟨areaIndex (0,8,9),false,(406403/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(152447/500000)⟩, ⟨areaIndex (0,2,8),false,(12229/20000)⟩, ⟨areaIndex (2,4,7),false,(234531/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 102,[74, 323, 32],⟨areaIndex (0,2,8),true,(389639/1000000)⟩⟩, .regular ⟨.polynomial 102,[11, 324, 33],⟨areaIndex (0,2,7),false,(194361/500000)⟩⟩,
   .regular ⟨.polynomial 52,[330, 58, 7],⟨areaIndex (0,3,4),true,(208241/500000)⟩⟩, .regular ⟨.polynomial 53,[331, 12, 10],⟨areaIndex (0,3,5),true,(524749/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[327, 326, 34],⟨areaIndex (0,8,9),true,(290659/1000000)⟩⟩, .regular ⟨.polynomial 55,[59, 60, 10],⟨areaIndex (1,3,4),true,(22417/50000)⟩⟩,
   .regular ⟨.polynomial 56,[321, 42, 75],⟨areaIndex (1,4,5),true,(23863/62500)⟩⟩, .regular ⟨.polynomial 58,[43, 26, 71],⟨areaIndex (1,5,8),true,(92089/250000)⟩⟩,
   .regular ⟨.polynomial 58,[33, 27, 72],⟨areaIndex (1,5,7),false,(146037/500000)⟩⟩, .regular ⟨.polynomial 104,[1, 77, 301],⟨areaIndex (1,5,9),true,(735083/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[318, 77, 33],⟨areaIndex (2,4,9),true,(96393/200000)⟩⟩, .regular ⟨.polynomial 60,[318, 43, 75],⟨areaIndex (2,5,8),true,(343569/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(343569/1000000)⟩, ⟨areaIndex (2,4,9),true,(96393/200000)⟩, ⟨areaIndex (1,5,9),true,(735083/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(146037/500000)⟩, ⟨areaIndex (1,5,8),true,(92089/250000)⟩, ⟨areaIndex (1,4,5),true,(23863/62500)⟩,
   ⟨areaIndex (1,3,4),true,(22417/50000)⟩, ⟨areaIndex (0,8,9),true,(290659/1000000)⟩, ⟨areaIndex (0,3,5),true,(524749/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(208241/500000)⟩, ⟨areaIndex (0,2,7),false,(194361/500000)⟩, ⟨areaIndex (0,2,8),true,(389639/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 4,[288, 0, 304],⟨areaIndex (2,8,9),false,(20607/50000)⟩⟩, .regular ⟨.polynomial 61,[18, 311, 308],⟨areaIndex (3,4,7),true,(322533/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[21, 312, 78],⟨areaIndex (3,5,7),true,(42587/125000)⟩⟩, .regular ⟨.polynomial 87,[310, 38, 45],⟨areaIndex (4,7,9),true,(19427/62500)⟩⟩,
   .regular ⟨.polynomial 63,[72, 338, 341, 339, 24],⟨areaIndex (0,4,7),true,(201593/1000000)⟩⟩, .regular ⟨.polynomial 88,[355, 6, 17, 334, 299],⟨areaIndex (1,2,4),true,(69167/500000)⟩⟩,
   .regular ⟨.polynomial 7,[356, 19, 55, 335, 300],⟨areaIndex (1,2,5),true,(136067/1000000)⟩⟩, .regular ⟨.polynomial 64,[21, 319, 330, 322, 52],⟨areaIndex (3,5,9),true,(123197/1000000)⟩⟩,
   .regular ⟨.polynomial 105,[63, 320, 9, 323, 53],⟨areaIndex (4,5,9),true,(64477/500000)⟩⟩, .regular ⟨.polynomial 11,[2, 52, 11, 328, 297],⟨areaIndex (1,5,7),true,(16559/125000)⟩⟩,
   .regular ⟨.polynomial 13,[24, 314, 10, 2, 298],⟨areaIndex (3,5,8),true,(129817/1000000)⟩⟩, .regular ⟨.polynomial 89,[346, 84, 345, 42, 35],⟨areaIndex (0,1,7),true,(9287/50000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(9287/50000)⟩, ⟨areaIndex (3,5,8),true,(129817/1000000)⟩, ⟨areaIndex (1,5,7),true,(16559/125000)⟩,
   ⟨areaIndex (4,5,9),true,(64477/500000)⟩, ⟨areaIndex (3,5,9),true,(123197/1000000)⟩, ⟨areaIndex (1,2,5),true,(136067/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(69167/500000)⟩, ⟨areaIndex (0,4,7),true,(201593/1000000)⟩, ⟨areaIndex (4,7,9),true,(19427/62500)⟩,
   ⟨areaIndex (3,5,7),true,(42587/125000)⟩, ⟨areaIndex (3,4,7),true,(322533/1000000)⟩, ⟨areaIndex (2,8,9),false,(20607/50000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 65,[347, 44, 346, 56, 36],⟨areaIndex (0,2,7),true,(198533/1000000)⟩⟩, .regular ⟨.polynomial 106,[24, 317, 20, 13, 12],⟨areaIndex (0,5,8),true,(165111/500000)⟩⟩,
   .regular ⟨.polynomial 66,[18, 324, 45, 3, 40],⟨areaIndex (1,3,8),true,(210477/1000000)⟩⟩, .regular ⟨.polynomial 17,[86, 28, 30, 344, 306],⟨areaIndex (0,2,9),true,(130431/500000)⟩⟩,
   .regular ⟨.polynomial 20,[76, 7, 31, 328, 309],⟨areaIndex (3,5,9),true,(124353/1000000)⟩⟩, .regular ⟨.polynomial 21,[354, 321, 24, 8, 309],⟨areaIndex (4,8,9),true,(115917/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[23, 359, 8, 27, 345, 26, 320],⟨areaIndex (4,5,7),true,(5353/31250)⟩⟩, .regular ⟨.polynomial 69,[23, 353, 323, 7, 21, 354, 52],⟨areaIndex (1,8,9),true,(148079/500000)⟩⟩,
   .regular ⟨.polynomial 23,[20, 354, 324, 7, 33, 355, 53],⟨areaIndex (2,8,9),true,(294817/1000000)⟩⟩, .regular ⟨.polynomial 23,[21, 355, 325, 8, 34, 356, 20],⟨areaIndex (0,5,7),true,(289587/1000000)⟩⟩,
   .regular ⟨.polynomial 107,[363, 2, 356, 7, 82, 53, 62],⟨areaIndex (3,7,9),true,(9733/62500)⟩⟩, .regular ⟨.polynomial 72,[37, 54, 20, 61, 342, 8, 60],⟨areaIndex (2,3,7),true,(133013/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(133013/500000)⟩, ⟨areaIndex (3,7,9),true,(9733/62500)⟩, ⟨areaIndex (0,5,7),true,(289587/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(294817/1000000)⟩, ⟨areaIndex (1,8,9),true,(148079/500000)⟩, ⟨areaIndex (4,5,7),true,(5353/31250)⟩,
   ⟨areaIndex (4,8,9),true,(115917/1000000)⟩, ⟨areaIndex (3,5,9),true,(124353/1000000)⟩, ⟨areaIndex (0,2,9),true,(130431/500000)⟩,
   ⟨areaIndex (1,3,8),true,(210477/1000000)⟩, ⟨areaIndex (0,5,8),true,(165111/500000)⟩, ⟨areaIndex (0,2,7),true,(198533/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 91,[21, 344, 334, 79, 13, 94, 69],⟨areaIndex (5,7,8),true,(33607/250000)⟩⟩, .regular ⟨.polynomial 92,[335, 26, 334, 95, 2, 345, 70],⟨areaIndex (7,8,9),true,(57293/500000)⟩⟩,
   .regular ⟨.polynomial 93,[32, 345, 24, 19, 353, 40, 72],⟨areaIndex (1,3,7),true,(135883/500000)⟩⟩, .regular ⟨.polynomial 74,[58, 40, 1, 20, 7, 346, 63],⟨areaIndex (1,7,9),true,(284209/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[378, 24, 357, 23, 12, 355, 51],⟨areaIndex (0,1,9),true,(76659/250000)⟩⟩, .regular ⟨.polynomial 27,[22, 25, 42, 356, 358, 10, 320],⟨areaIndex (2,4,7),true,(132871/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[25, 334, 337, 45, 365, 21, 55],⟨areaIndex (0,4,8),true,(40439/200000)⟩⟩, .regular ⟨.polynomial 79,[7, 335, 341, 44, 75, 14, 56],⟨areaIndex (2,3,8),true,(227101/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[20, 10, 35],⟨areaIndex (0,1,5),true,(183253/1000000)⟩⟩, .regular ⟨.polynomial 109,[20, 11, 61],⟨areaIndex (0,2,5),true,(280811/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[44, 67, 353],⟨areaIndex (0,2,5),false,(700551/1000000)⟩⟩, .regular ⟨.polynomial 34,[22, 370, 79],⟨areaIndex (0,2,8),true,(421261/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(421261/1000000)⟩, ⟨areaIndex (0,2,5),false,(700551/1000000)⟩, ⟨areaIndex (0,2,5),true,(280811/1000000)⟩,
   ⟨areaIndex (0,1,5),true,(183253/1000000)⟩, ⟨areaIndex (2,3,8),true,(227101/1000000)⟩, ⟨areaIndex (0,4,8),true,(40439/200000)⟩,
   ⟨areaIndex (2,4,7),true,(132871/1000000)⟩, ⟨areaIndex (0,1,9),true,(76659/250000)⟩, ⟨areaIndex (1,7,9),true,(284209/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(135883/500000)⟩, ⟨areaIndex (7,8,9),true,(57293/500000)⟩, ⟨areaIndex (5,7,8),true,(33607/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 110,[0, 56, 15],⟨areaIndex (0,2,9),true,(12387/40000)⟩⟩, .regular ⟨.polynomial 35,[378, 371, 14],⟨areaIndex (0,3,9),true,(10679/31250)⟩⟩,
   .regular ⟨.polynomial 81,[373, 372, 12],⟨areaIndex (0,8,9),true,(150293/500000)⟩⟩, .regular ⟨.polynomial 98,[29, 70, 14],⟨areaIndex (1,5,8),true,(38427/100000)⟩⟩,
   .regular ⟨.polynomial 99,[0, 20, 344],⟨areaIndex (1,5,9),true,(193357/250000)⟩⟩, .regular ⟨.polynomial 38,[9, 361, 58],⟨areaIndex (2,3,4),true,(228317/500000)⟩⟩,
   .regular ⟨.polynomial 39,[12, 361, 23],⟨areaIndex (2,4,5),true,(397167/1000000)⟩⟩, .regular ⟨.polynomial 41,[362, 87, 18],⟨areaIndex (2,5,8),true,(89289/250000)⟩⟩,
   .regular ⟨.polynomial 82,[0, 332, 348],⟨areaIndex (2,8,9),false,(398553/1000000)⟩⟩, .regular ⟨.polynomial 82,[1, 24, 349],⟨areaIndex (2,5,9),true,(744973/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[2, 334, 25],⟨areaIndex (5,8,9),false,(3074/15625)⟩⟩, .regular ⟨.polynomial 42,[354, 29, 21],⟨areaIndex (4,7,9),true,(323503/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(323503/1000000)⟩, ⟨areaIndex (5,8,9),false,(3074/15625)⟩, ⟨areaIndex (2,5,9),true,(744973/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(398553/1000000)⟩, ⟨areaIndex (2,5,8),true,(89289/250000)⟩, ⟨areaIndex (2,4,5),true,(397167/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(228317/500000)⟩, ⟨areaIndex (1,5,9),true,(193357/250000)⟩, ⟨areaIndex (1,5,8),true,(38427/100000)⟩,
   ⟨areaIndex (0,8,9),true,(150293/500000)⟩, ⟨areaIndex (0,3,9),true,(10679/31250)⟩, ⟨areaIndex (0,2,9),true,(12387/40000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 43,[23, 352, 22],⟨areaIndex (5,7,9),true,(171007/500000)⟩⟩, .support 100 ⟨areaIndex (0,5,7), areaIndex (0,1,5), areaIndex (1,5,7), (1023/1000)⟩ [27, 349] ⟨areaIndex (1,5,7),true,(71313/500000)⟩,
   .regular ⟨.polynomial 111,[66],⟨areaIndex (0,1,5),false,(501513/1000000)⟩⟩, .regular ⟨.polynomial 46,[9],⟨areaIndex (2,4,5),false,(271683/500000)⟩⟩,
   .regular ⟨.polynomial 46,[9],⟨areaIndex (2,3,4),false,(602833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[354, 380, 48, 41, 17, 91, 373],⟨areaIndex (2,7,8),true,(67427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,5,8, true⟩,[94, 85, 389, 42, 40, 14],⟨areaIndex (5,7,8),true,(3383/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[348, 7, 389, 50, 405, 49, 384],⟨areaIndex (1,2,7),true,(9779/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[349, 38, 17, 25, 406, 50, 385],⟨areaIndex (1,2,8),true,(54241/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,0,1, true⟩,[349, 361, 18, 43, 6, 355],⟨areaIndex (0,1,8),false,(271289/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,0,5, false⟩,[350, 362, 19, 44, 350],⟨areaIndex (0,5,8),false,(486551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,5, false⟩,[351, 363, 20, 45, 26, 350],⟨areaIndex (1,5,8),false,(509687/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(509687/1000000)⟩, ⟨areaIndex (0,5,8),false,(486551/1000000)⟩, ⟨areaIndex (0,1,8),false,(271289/500000)⟩,
   ⟨areaIndex (1,2,8),true,(54241/500000)⟩, ⟨areaIndex (1,2,7),true,(9779/100000)⟩, ⟨areaIndex (5,7,8),true,(3383/25000)⟩,
   ⟨areaIndex (2,7,8),true,(67427/500000)⟩, ⟨areaIndex (2,3,4),false,(602833/1000000)⟩, ⟨areaIndex (2,4,5),false,(271683/500000)⟩,
   ⟨areaIndex (0,1,5),false,(501513/1000000)⟩, ⟨areaIndex (1,5,7),true,(71313/500000)⟩, ⟨areaIndex (5,7,9),true,(171007/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,1,9, false⟩,[352, 364, 21, 46, 31, 19],⟨areaIndex (1,8,9),true,(296543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,2,5, false⟩,[353, 365, 22, 47, 27, 349],⟨areaIndex (2,5,8),false,(219753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,9, true⟩,[354, 366, 23, 48, 399, 53],⟨areaIndex (4,8,9),true,(29343/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, true⟩,[83, 37, 397, 398, 32, 400],⟨areaIndex (0,4,7),true,(102541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[4, 9, 95, 14, 13, 5],⟨areaIndex (0,5,7),false,(381839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[5, 10, 96, 15, 394, 19, 44],⟨areaIndex (2,7,9),true,(299609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[13, 83, 386, 34, 10, 39, 393],⟨areaIndex (1,7,8),true,(121663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,5, false⟩,[5, 12, 13, 386, 5],⟨areaIndex (2,5,7),false,(42333/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[6, 13, 14, 387, 310, 86],⟨areaIndex (3,5,7),false,(497543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,5,8, false⟩,[7, 14, 15, 388, 7],⟨areaIndex (5,7,8),false,(52913/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,5,9, false⟩,[8, 15, 16, 389, 358, 23],⟨areaIndex (5,7,9),false,(450341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,8,9, false⟩,[9, 16, 17, 390, 26, 375],⟨areaIndex (7,8,9),false,(40849/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (7,8,9),false,(40849/250000)⟩, ⟨areaIndex (5,7,9),false,(450341/1000000)⟩, ⟨areaIndex (5,7,8),false,(52913/250000)⟩,
   ⟨areaIndex (3,5,7),false,(497543/1000000)⟩, ⟨areaIndex (2,5,7),false,(42333/250000)⟩, ⟨areaIndex (1,7,8),true,(121663/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(299609/1000000)⟩, ⟨areaIndex (0,5,7),false,(381839/1000000)⟩, ⟨areaIndex (0,4,7),true,(102541/500000)⟩,
   ⟨areaIndex (4,8,9),true,(29343/250000)⟩, ⟨areaIndex (2,5,8),false,(219753/500000)⟩, ⟨areaIndex (1,8,9),true,(296543/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,2,8, true⟩,[360, 23, 6, 391, 10, 51],⟨areaIndex (2,7,8),false,(22741/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,5, false⟩,[361, 24, 7, 392, 30, 64],⟨areaIndex (4,5,7),true,(174181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,2, true⟩,[362, 378, 53, 30, 39, 368],⟨areaIndex (0,2,8),false,(37613/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[363, 379, 54, 31, 41, 90],⟨areaIndex (0,5,8),true,(334053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,9, true⟩,[364, 380, 55, 32, 39, 368],⟨areaIndex (0,8,9),false,(189689/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[365, 381, 56, 33, 406, 368],⟨areaIndex (1,8,9),false,(439223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[366, 382, 57, 34, 92, 61],⟨areaIndex (3,5,8),true,(33069/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,3,4, false⟩,[8, 53, 383, 24, 394, 77, 391],⟨areaIndex (3,4,8),true,(351/2500)⟩⟩,
   .regular ⟨.polynomial 84,[415, 25],⟨areaIndex (0,5,9),true,(73517/100000)⟩⟩, .regular ⟨.polynomial 49,[27, 391],⟨areaIndex (2,3,5),true,(45919/62500)⟩⟩,
   .regular ⟨.polynomial 0,[28, 56],⟨areaIndex (2,5,9),true,(75629/100000)⟩⟩, .regular ⟨.polynomial 51,[71, 418, 16],⟨areaIndex (0,1,8),true,(400403/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(400403/1000000)⟩, ⟨areaIndex (2,5,9),true,(75629/100000)⟩, ⟨areaIndex (2,3,5),true,(45919/62500)⟩,
   ⟨areaIndex (0,5,9),true,(73517/100000)⟩, ⟨areaIndex (3,4,8),true,(351/2500)⟩, ⟨areaIndex (3,5,8),true,(33069/250000)⟩,
   ⟨areaIndex (1,8,9),false,(439223/1000000)⟩, ⟨areaIndex (0,8,9),false,(189689/500000)⟩, ⟨areaIndex (0,5,8),true,(334053/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(37613/62500)⟩, ⟨areaIndex (4,5,7),true,(174181/1000000)⟩, ⟨areaIndex (2,7,8),false,(22741/125000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 85,[71, 20, 54],⟨areaIndex (0,2,4),true,(268243/500000)⟩⟩, .regular ⟨.polynomial 102,[72, 420, 31],⟨areaIndex (0,2,8),true,(426387/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[426, 10, 7],⟨areaIndex (0,3,5),true,(559329/1000000)⟩⟩, .regular ⟨.polynomial 56,[414, 37, 13],⟨areaIndex (1,4,5),true,(409807/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[38, 21, 33],⟨areaIndex (1,5,8),true,(399609/1000000)⟩⟩, .regular ⟨.polynomial 104,[0, 28, 393],⟨areaIndex (1,5,9),true,(24661/31250)⟩⟩,
   .regular ⟨.polynomial 59,[60, 409, 16],⟨areaIndex (2,4,5),true,(100013/250000)⟩⟩, .regular ⟨.polynomial 86,[411, 70, 28],⟨areaIndex (2,4,9),true,(505189/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[411, 38, 37],⟨areaIndex (2,5,8),true,(181587/500000)⟩⟩, .regular ⟨.polynomial 4,[381, 0, 397],⟨areaIndex (2,8,9),false,(78507/200000)⟩⟩,
   .regular ⟨.polynomial 61,[14, 404, 401],⟨areaIndex (3,4,7),true,(204/625)⟩⟩, .regular ⟨.polynomial 62,[16, 405, 40],⟨areaIndex (3,5,7),true,(90149/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(90149/250000)⟩, ⟨areaIndex (3,4,7),true,(204/625)⟩, ⟨areaIndex (2,8,9),false,(78507/200000)⟩,
   ⟨areaIndex (2,5,8),true,(181587/500000)⟩, ⟨areaIndex (2,4,9),true,(505189/1000000)⟩, ⟨areaIndex (2,4,5),true,(100013/250000)⟩,
   ⟨areaIndex (1,5,9),true,(24661/31250)⟩, ⟨areaIndex (1,5,8),true,(399609/1000000)⟩, ⟨areaIndex (1,4,5),true,(409807/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(559329/1000000)⟩, ⟨areaIndex (0,2,8),true,(426387/1000000)⟩, ⟨areaIndex (0,2,4),true,(268243/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 87,[403, 33, 70],⟨areaIndex (4,7,9),true,(162479/500000)⟩⟩, .regular ⟨.polynomial 112,[42, 401, 71],⟨areaIndex (5,7,9),true,(171453/500000)⟩⟩,
   .regular ⟨.polynomial 88,[448, 6, 13, 427, 392],⟨areaIndex (1,2,4),true,(9339/62500)⟩⟩, .regular ⟨.polynomial 7,[449, 16, 65, 428, 393],⟨areaIndex (1,2,5),true,(4649/31250)⟩⟩,
   .regular ⟨.polynomial 64,[18, 412, 423, 415, 47],⟨areaIndex (3,5,9),true,(127691/1000000)⟩⟩, .regular ⟨.polynomial 105,[10, 413, 9, 416, 48],⟨areaIndex (4,5,9),true,(34913/250000)⟩⟩,
   .regular ⟨.polynomial 11,[2, 4, 12, 421, 390],⟨areaIndex (1,5,7),true,(146581/1000000)⟩⟩, .regular ⟨.polynomial 13,[21, 407, 10, 2, 391],⟨areaIndex (3,5,8),true,(33787/250000)⟩⟩,
   .regular ⟨.polynomial 89,[439, 76, 438, 37, 32],⟨areaIndex (0,1,7),true,(231009/1000000)⟩⟩, .regular ⟨.polynomial 65,[440, 39, 439, 51, 33],⟨areaIndex (0,2,7),true,(247283/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[447, 8, 440, 10, 41],⟨areaIndex (3,7,9),true,(171343/1000000)⟩⟩, .regular ⟨.polynomial 15,[442, 10, 441, 414, 35],⟨areaIndex (0,4,7),true,(3717/15625)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(3717/15625)⟩, ⟨areaIndex (3,7,9),true,(171343/1000000)⟩, ⟨areaIndex (0,2,7),true,(247283/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(231009/1000000)⟩, ⟨areaIndex (3,5,8),true,(33787/250000)⟩, ⟨areaIndex (1,5,7),true,(146581/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(34913/250000)⟩, ⟨areaIndex (3,5,9),true,(127691/1000000)⟩, ⟨areaIndex (1,2,5),true,(4649/31250)⟩,
   ⟨areaIndex (1,2,4),true,(9339/62500)⟩, ⟨areaIndex (5,7,9),true,(171453/500000)⟩, ⟨areaIndex (4,7,9),true,(162479/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 113,[54, 1, 42, 418, 36],⟨areaIndex (2,3,7),true,(311941/1000000)⟩⟩, .regular ⟨.polynomial 114,[25, 413, 70, 20, 50],⟨areaIndex (1,8,9),true,(323407/1000000)⟩⟩,
   .regular ⟨.polynomial 115,[445, 0, 71, 43, 38],⟨areaIndex (0,1,8),true,(203943/500000)⟩⟩, .regular ⟨.polynomial 106,[25, 415, 72, 18, 17],⟨areaIndex (0,5,8),true,(189561/500000)⟩⟩,
   .regular ⟨.polynomial 116,[447, 49, 73, 419, 40],⟨areaIndex (0,4,8),true,(3717/15625)⟩⟩, .regular ⟨.polynomial 117,[56, 420, 46, 433, 40],⟨areaIndex (1,4,8),true,(7353/62500)⟩⟩,
   .regular ⟨.polynomial 66,[25, 424, 47, 10, 44],⟨areaIndex (1,3,8),true,(126637/500000)⟩⟩, .regular ⟨.polynomial 118,[0, 419, 26, 424, 37],⟨areaIndex (3,5,8),true,(138239/1000000)⟩⟩,
   .regular ⟨.polynomial 119,[49, 425, 6, 426, 44],⟨areaIndex (1,3,8),true,(6333/25000)⟩⟩, .regular ⟨.polynomial 120,[24, 427, 63, 1, 47],⟨areaIndex (2,3,8),true,(247657/1000000)⟩⟩,
   .regular ⟨.polynomial 121,[0, 422, 25, 427, 24],⟨areaIndex (3,5,8),true,(144719/1000000)⟩⟩, .regular ⟨.polynomial 20,[81, 17, 38, 431, 412],⟨areaIndex (3,5,9),true,(2061/15625)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(2061/15625)⟩, ⟨areaIndex (3,5,8),true,(144719/1000000)⟩, ⟨areaIndex (2,3,8),true,(247657/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(6333/25000)⟩, ⟨areaIndex (3,5,8),true,(138239/1000000)⟩, ⟨areaIndex (1,3,8),true,(126637/500000)⟩,
   ⟨areaIndex (1,4,8),true,(7353/62500)⟩, ⟨areaIndex (0,4,8),true,(3717/15625)⟩, ⟨areaIndex (0,5,8),true,(189561/500000)⟩,
   ⟨areaIndex (0,1,8),true,(203943/500000)⟩, ⟨areaIndex (1,8,9),true,(323407/1000000)⟩, ⟨areaIndex (2,3,7),true,(311941/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 68,[17, 460, 53, 33, 31, 461, 50],⟨areaIndex (0,1,3),true,(70189/125000)⟩⟩, .regular ⟨.polynomial 122,[32, 83, 425, 0, 31, 461, 43],⟨areaIndex (0,3,5),true,(596893/1000000)⟩⟩,
   .regular ⟨.polynomial 123,[441, 462, 68, 0, 29, 463, 52],⟨areaIndex (0,2,3),true,(580753/1000000)⟩⟩, .regular ⟨.polynomial 124,[30, 85, 427, 0, 40, 463, 29],⟨areaIndex (0,3,5),true,(632941/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[35, 458, 428, 19, 34, 459, 59],⟨areaIndex (1,8,9),true,(86449/250000)⟩⟩, .regular ⟨.polynomial 23,[32, 459, 429, 19, 42, 460, 31],⟨areaIndex (0,5,7),true,(323811/1000000)⟩⟩,
   .regular ⟨.polynomial 125,[27, 461, 453, 40, 70, 13, 68],⟨areaIndex (2,4,7),true,(141571/1000000)⟩⟩, .regular ⟨.polynomial 126,[27, 462, 446, 16, 71, 15, 52],⟨areaIndex (1,5,7),true,(147627/1000000)⟩⟩,
   .regular ⟨.polynomial 127,[40, 463, 0, 15, 455, 16, 70],⟨areaIndex (4,5,7),true,(199951/1000000)⟩⟩, .regular ⟨.polynomial 128,[3, 15, 464, 41, 17, 456, 59],⟨areaIndex (0,1,4),true,(65831/125000)⟩⟩,
   .regular ⟨.polynomial 129,[434, 0, 91, 42, 49, 16, 71],⟨areaIndex (1,4,9),true,(265801/500000)⟩⟩, .regular ⟨.polynomial 130,[441, 0, 440, 458, 24, 17, 59],⟨areaIndex (1,3,4),true,(239437/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(239437/500000)⟩, ⟨areaIndex (1,4,9),true,(265801/500000)⟩, ⟨areaIndex (0,1,4),true,(65831/125000)⟩,
   ⟨areaIndex (4,5,7),true,(199951/1000000)⟩, ⟨areaIndex (1,5,7),true,(147627/1000000)⟩, ⟨areaIndex (2,4,7),true,(141571/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(323811/1000000)⟩, ⟨areaIndex (1,8,9),true,(86449/250000)⟩, ⟨areaIndex (0,3,5),true,(632941/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(580753/1000000)⟩, ⟨areaIndex (0,3,5),true,(596893/1000000)⟩, ⟨areaIndex (0,1,3),true,(70189/125000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 131,[8, 65, 6, 15, 473, 43, 74],⟨areaIndex (3,5,7),true,(361601/1000000)⟩⟩, .regular ⟨.polynomial 107,[474, 8, 467, 16, 95, 66, 75],⟨areaIndex (3,7,9),true,(44829/250000)⟩⟩,
   .regular ⟨.polynomial 25,[453, 9, 36, 77, 51, 67, 74],⟨areaIndex (2,7,9),true,(316607/1000000)⟩⟩, .regular ⟨.polynomial 91,[2, 455, 445, 44, 16, 8, 82],⟨areaIndex (5,7,8),true,(151487/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[446, 44, 445, 9, 2, 456, 83],⟨areaIndex (7,8,9),true,(1593/12500)⟩⟩, .regular ⟨.polynomial 93,[5, 456, 42, 37, 464, 55, 85],⟨areaIndex (1,3,7),true,(11883/40000)⟩⟩,
   .regular ⟨.polynomial 132,[49, 4, 442, 0, 48, 448, 69],⟨areaIndex (1,8,9),true,(21691/62500)⟩⟩, .regular ⟨.polynomial 133,[46, 5, 443, 30, 56, 449, 45],⟨areaIndex (3,5,7),true,(41899/100000)⟩⟩,
   .regular ⟨.polynomial 27,[40, 43, 57, 467, 469, 11, 431],⟨areaIndex (2,4,7),true,(143439/1000000)⟩⟩, .regular ⟨.polynomial 79,[32, 445, 451, 58, 87, 21, 70],⟨areaIndex (2,3,8),true,(260099/1000000)⟩⟩,
   .regular ⟨.polynomial 134,[42, 5, 461, 3, 86, 446, 48],⟨areaIndex (1,5,7),true,(38423/250000)⟩⟩, .regular ⟨.polynomial 135,[38, 478, 76],⟨areaIndex (0,1,8),true,(55709/125000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(55709/125000)⟩, ⟨areaIndex (1,5,7),true,(38423/250000)⟩, ⟨areaIndex (2,3,8),true,(260099/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(143439/1000000)⟩, ⟨areaIndex (3,5,7),true,(41899/100000)⟩, ⟨areaIndex (1,8,9),true,(21691/62500)⟩,
   ⟨areaIndex (1,3,7),true,(11883/40000)⟩, ⟨areaIndex (7,8,9),true,(1593/12500)⟩, ⟨areaIndex (5,7,8),true,(151487/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(316607/1000000)⟩, ⟨areaIndex (3,7,9),true,(44829/250000)⟩, ⟨areaIndex (3,5,7),true,(361601/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 136,[0, 67, 5],⟨areaIndex (0,1,9),true,(8267/20000)⟩⟩, .regular ⟨.polynomial 109,[39, 19, 77],⟨areaIndex (0,2,5),true,(200881/500000)⟩⟩,
   .regular ⟨.polynomial 34,[40, 481, 92],⟨areaIndex (0,2,8),true,(475137/1000000)⟩⟩, .regular ⟨.polynomial 81,[482, 481, 10],⟨areaIndex (0,8,9),true,(1959/6250)⟩⟩,
   .regular ⟨.polynomial 137,[10, 5, 8],⟨areaIndex (1,3,5),true,(869757/1000000)⟩⟩, .regular ⟨.polynomial 98,[6, 82, 13],⟨areaIndex (1,5,8),true,(213421/500000)⟩⟩,
   .regular ⟨.polynomial 99,[0, 11, 454],⟨areaIndex (1,5,9),true,(433449/500000)⟩⟩, .regular ⟨.polynomial 39,[10, 470, 22],⟨areaIndex (2,4,5),true,(43639/100000)⟩⟩,
   .regular ⟨.polynomial 138,[471, 440, 17],⟨areaIndex (5,7,9),false,(219551/500000)⟩⟩, .regular ⟨.polynomial 139,[13, 19, 0],⟨areaIndex (3,5,9),true,(39801/250000)⟩⟩,
   .regular ⟨.polynomial 46,[2],⟨areaIndex (2,3,4),false,(56361/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[456, 482, 47, 50, 8, 98, 475],⟨areaIndex (2,7,8),true,(71371/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(71371/500000)⟩, ⟨areaIndex (2,3,4),false,(56361/100000)⟩, ⟨areaIndex (3,5,9),true,(39801/250000)⟩,
   ⟨areaIndex (5,7,9),false,(219551/500000)⟩, ⟨areaIndex (2,4,5),true,(43639/100000)⟩, ⟨areaIndex (1,5,9),true,(433449/500000)⟩,
   ⟨areaIndex (1,5,8),true,(213421/500000)⟩, ⟨areaIndex (1,3,5),true,(869757/1000000)⟩, ⟨areaIndex (0,8,9),true,(1959/6250)⟩,
   ⟨areaIndex (0,2,8),true,(475137/1000000)⟩, ⟨areaIndex (0,2,5),true,(200881/500000)⟩, ⟨areaIndex (0,1,9),true,(8267/20000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,5,8, true⟩,[98, 89, 491, 51, 44, 6],⟨areaIndex (5,7,8),true,(158173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,9, false⟩,[449, 461, 9, 45, 12, 6],⟨areaIndex (1,8,9),true,(176201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,2,5, false⟩,[450, 462, 10, 46, 12, 446],⟨areaIndex (2,5,8),false,(41433/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,5, false⟩,[450, 463, 1, 9, 10, 5],⟨areaIndex (3,5,8),true,(155527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[5, 80, 480, 18, 5],⟨areaIndex (2,3,8),false,(33021/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[2, 4, 5, 480, 0, 1],⟨areaIndex (3,7,8),false,(88749/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(88749/1000000)⟩, ⟨areaIndex (2,3,8),false,(33021/100000)⟩, ⟨areaIndex (3,5,8),true,(155527/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(41433/100000)⟩, ⟨areaIndex (1,8,9),true,(176201/500000)⟩, ⟨areaIndex (5,7,8),true,(158173/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  exact false_of_endpoints (l := 472) (u := 0)
    (index := areaIndex (3,7,8)) (low := (93/1000))
    (high := (88749/1000000)) hb38
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmppppStage0
