module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(168467/200000)), ((105659/1000000),(589857/1000000)), ((93/250),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(881867/1000000)), ((415943/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(788867/1000000)), ((119811/1000000),(200087/250000)), ((55857/250000),(907/1000)), ((508943/1000000),(907/1000)), ((557493/1000000),(1)), ((119813/1000000),(119149/157000))]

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
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false,
   Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(84520427471/100000000000)⟩, ⟨areaIndex (3,4,5),false,(584057/1000000)⟩, ⟨areaIndex (2,4,9),false,(130330263809/157000000000)⟩,
   ⟨areaIndex (2,4,5),false,(881867/1000000)⟩, ⟨areaIndex (1,4,9),false,(894341/1000000)⟩, ⟨areaIndex (1,4,5),false,(881867/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩, ⟨areaIndex (0,3,9),false,(787187/1000000)⟩, ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,8),false,(164204754911/200000000000)⟩, ⟨areaIndex (0,2,4),false,(881867/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(179872185911/200000000000)⟩, ⟨areaIndex (0,1,4),false,(16716544867/20000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(415943/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(415943/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (84520427471/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (584057/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (130330263809/157000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881867/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881867/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (440094394341/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787187/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (212224997253/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (164204754911/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881867/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179872185911/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (16716544867/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (176095620581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (415943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (415943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,3,4,7,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 7 3 4 5 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 7 0 2 4 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 7 2 3 4 5

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 3 5 1 4 8 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 3 5 2 4 8 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 3 8 0 4 5 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 5 8 0 3 4 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,8,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (4,5,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def terms19 : SignedPoly := [((1),[(3,4,7),(3,4,5)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(3,5,7)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 7) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (0,1,8) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,2,3) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,2,8) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,3,4) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,3,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (1,4,5) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,3,4) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,4,5) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,4,9) 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (2,5,8) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 4 9 2 3 5 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def terms35 : SignedPoly := [((1),[(3,4,7),(2,3,4)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(2,4,7)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation36 : Relation := .six 2 5 0 3 4 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 46, 17],⟨areaIndex (0,4,7),false,(508189/1000000)⟩⟩, .regular ⟨.polynomial 1,[66, 52, 65, 57, 12],⟨areaIndex (0,1,9),true,(10261/100000)⟩⟩,
   .regular ⟨.polynomial 2,[57, 48, 56, 53, 9],⟨areaIndex (0,4,7),true,(14369/125000)⟩⟩, .regular ⟨.polynomial 3,[38, 26, 37, 28, 4],⟨areaIndex (2,3,8),true,(1729/15625)⟩⟩,
   .regular ⟨.polynomial 4,[64, 20, 55, 34, 6],⟨areaIndex (0,4,8),true,(21801/200000)⟩⟩, .regular ⟨.polynomial 5,[59, 22, 51, 31, 4],⟨areaIndex (3,7,9),true,(20423/200000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 35, 57, 48, 10],⟨areaIndex (0,2,9),true,(104177/1000000)⟩⟩, .regular ⟨.polynomial 7,[34, 53, 26, 61, 31, 57, 6],⟨areaIndex (3,5,9),true,(59567/500000)⟩⟩,
   .regular ⟨.polynomial 8,[37, 70, 59, 52, 1, 48, 19],⟨areaIndex (1,7,9),true,(113597/1000000)⟩⟩, .regular ⟨.polynomial 9,[44, 46, 36, 53, 43, 49, 12],⟨areaIndex (1,3,7),true,(10271/100000)⟩⟩,
   .regular ⟨.polynomial 10,[49, 2, 26, 51, 48, 33, 11],⟨areaIndex (1,8,9),true,(64813/500000)⟩⟩, .regular ⟨.polynomial 11,[41, 3, 27, 45, 40, 34, 12],⟨areaIndex (2,8,9),true,(64813/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(64813/500000)⟩, ⟨areaIndex (1,8,9),true,(64813/500000)⟩, ⟨areaIndex (1,3,7),true,(10271/100000)⟩,
   ⟨areaIndex (1,7,9),true,(113597/1000000)⟩, ⟨areaIndex (3,5,9),true,(59567/500000)⟩, ⟨areaIndex (0,2,9),true,(104177/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(20423/200000)⟩, ⟨areaIndex (0,4,8),true,(21801/200000)⟩, ⟨areaIndex (2,3,8),true,(1729/15625)⟩,
   ⟨areaIndex (0,4,7),true,(14369/125000)⟩, ⟨areaIndex (0,1,9),true,(10261/100000)⟩, ⟨areaIndex (0,4,7),false,(508189/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[64, 33, 60, 37, 63, 35, 12],⟨areaIndex (0,3,8),true,(24207/250000)⟩⟩, .regular ⟨.polynomial 13,[37, 62, 64, 36, 66, 33, 21],⟨areaIndex (5,8,9),true,(7299/62500)⟩⟩,
   .regular ⟨.polynomial 14,[1, 9, 39],⟨areaIndex (0,3,4),true,(298833/1000000)⟩⟩, .regular ⟨.polynomial 15,[69, 61, 9],⟨areaIndex (0,3,9),true,(57623/200000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 46, 41],⟨areaIndex (2,3,4),true,(18541/62500)⟩⟩, .regular ⟨.polynomial 17,[47, 5, 33],⟨areaIndex (2,4,9),true,(157813/500000)⟩⟩,
   .regular ⟨.polynomial 18,[38, 34, 4],⟨areaIndex (4,5,9),true,(4731/15625)⟩⟩, .support 19 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [45, 20] ⟨areaIndex (3,5,7),true,(119711/1000000)⟩,
   .regular ⟨.polynomial 20,[47],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(43959/62500)⟩⟩,
   .regular ⟨.polynomial 21,[54],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[37, 13, 77, 85, 72, 59, 46],⟨areaIndex (5,7,8),true,(56323/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(56323/500000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(43959/62500)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (3,5,7),true,(119711/1000000)⟩, ⟨areaIndex (4,5,9),true,(4731/15625)⟩,
   ⟨areaIndex (2,4,9),true,(157813/500000)⟩, ⟨areaIndex (2,3,4),true,(18541/62500)⟩, ⟨areaIndex (0,3,9),true,(57623/200000)⟩,
   ⟨areaIndex (0,3,4),true,(298833/1000000)⟩, ⟨areaIndex (5,8,9),true,(7299/62500)⟩, ⟨areaIndex (0,3,8),true,(24207/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[37, 64, 21, 86, 81, 67, 54],⟨areaIndex (2,7,8),true,(22739/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[38, 65, 22, 87, 18, 67, 7],⟨areaIndex (2,7,9),true,(59507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[36, 1, 73, 84, 10, 59, 47],⟨areaIndex (3,7,9),true,(120019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,4, true⟩,[34, 0, 73, 81, 12, 78],⟨areaIndex (0,4,7),true,(23459/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[35, 1, 74, 82, 80, 55, 9],⟨areaIndex (4,5,7),true,(69879/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,9, false⟩,[36, 2, 75, 83, 35, 53],⟨areaIndex (4,7,9),false,(661227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[35, 1, 67, 70, 75, 13, 64],⟨areaIndex (2,3,7),true,(74267/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[35, 47, 20, 70, 96, 42, 40],⟨areaIndex (0,2,8),false,(380479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[9, 57, 62, 28, 11, 10],⟨areaIndex (2,5,8),false,(625291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[12, 13, 61, 2, 10, 34],⟨areaIndex (3,4,7),false,(599789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,7, true⟩,[36, 50, 22, 64, 78, 74, 25],⟨areaIndex (1,7,8),true,(95307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[2, 11, 10, 63, 100, 98, 96],⟨areaIndex (0,1,7),true,(120663/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(120663/1000000)⟩, ⟨areaIndex (1,7,8),true,(95307/1000000)⟩, ⟨areaIndex (3,4,7),false,(599789/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(625291/1000000)⟩, ⟨areaIndex (0,2,8),false,(380479/500000)⟩, ⟨areaIndex (2,3,7),true,(74267/500000)⟩,
   ⟨areaIndex (4,7,9),false,(661227/1000000)⟩, ⟨areaIndex (4,5,7),true,(69879/500000)⟩, ⟨areaIndex (0,4,7),true,(23459/200000)⟩,
   ⟨areaIndex (3,7,9),true,(120019/1000000)⟩, ⟨areaIndex (2,7,9),true,(59507/500000)⟩, ⟨areaIndex (2,7,8),true,(22739/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[37, 56, 59, 61, 90, 8, 86],⟨areaIndex (0,7,8),true,(24217/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[38, 57, 60, 62, 20, 71],⟨areaIndex (2,3,8),true,(113467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[39, 58, 61, 63, 17, 16],⟨areaIndex (2,5,8),false,(75423/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[5, 57, 61, 64, 72, 21, 13],⟨areaIndex (2,8,9),true,(4111/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,4, true⟩,[10, 55, 56, 58, 12, 91],⟨areaIndex (0,4,8),true,(57053/500000)⟩⟩, .regular ⟨.polynomial 22,[4, 59],⟨areaIndex (0,4,9),true,(348359/500000)⟩⟩,
   .regular ⟨.polynomial 23,[6, 5, 7],⟨areaIndex (0,1,8),true,(156419/500000)⟩⟩, .regular ⟨.polynomial 24,[101, 97, 12],⟨areaIndex (0,2,3),true,(167267/500000)⟩⟩,
   .regular ⟨.polynomial 25,[102, 7, 19],⟨areaIndex (0,2,8),true,(303563/1000000)⟩⟩, .regular ⟨.polynomial 26,[32, 4, 70],⟨areaIndex (0,3,4),true,(151967/500000)⟩⟩,
   .regular ⟨.polynomial 27,[100, 92, 19],⟨areaIndex (0,3,9),true,(306019/1000000)⟩⟩, .regular ⟨.polynomial 28,[87, 84, 18],⟨areaIndex (1,4,5),true,(162879/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(162879/500000)⟩, ⟨areaIndex (0,3,9),true,(306019/1000000)⟩, ⟨areaIndex (0,3,4),true,(151967/500000)⟩,
   ⟨areaIndex (0,2,8),true,(303563/1000000)⟩, ⟨areaIndex (0,2,3),true,(167267/500000)⟩, ⟨areaIndex (0,1,8),true,(156419/500000)⟩,
   ⟨areaIndex (0,4,9),true,(348359/500000)⟩, ⟨areaIndex (0,4,8),true,(57053/500000)⟩, ⟨areaIndex (2,8,9),true,(4111/31250)⟩,
   ⟨areaIndex (2,5,8),false,(75423/125000)⟩, ⟨areaIndex (2,3,8),true,(113467/1000000)⟩, ⟨areaIndex (0,7,8),true,(24217/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[10, 78, 73],⟨areaIndex (2,3,4),true,(299467/1000000)⟩⟩, .regular ⟨.polynomial 30,[80, 77, 20],⟨areaIndex (2,4,5),true,(162879/500000)⟩⟩,
   .regular ⟨.polynomial 31,[80, 10, 66],⟨areaIndex (2,4,9),true,(19847/62500)⟩⟩, .regular ⟨.polynomial 32,[79, 26, 27],⟨areaIndex (2,5,8),true,(319341/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 98, 106, 10, 59],⟨areaIndex (0,4,7),true,(118219/1000000)⟩⟩, .regular ⟨.polynomial 33,[0, 69, 11, 71, 23],⟨areaIndex (0,4,8),true,(57309/500000)⟩⟩,
   .regular ⟨.polynomial 7,[81, 100, 35, 108, 78, 104, 53],⟨areaIndex (3,5,9),true,(123487/1000000)⟩⟩, .regular ⟨.polynomial 9,[6, 92, 82, 99, 89, 95, 33],⟨areaIndex (1,3,7),true,(65743/500000)⟩⟩,
   .regular ⟨.polynomial 11,[86, 1, 72, 90, 5, 79, 57],⟨areaIndex (2,8,9),true,(68229/500000)⟩⟩, .regular ⟨.polynomial 12,[109, 78, 105, 82, 15, 80, 57],⟨areaIndex (0,3,8),true,(97127/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[92, 74, 81, 7, 6, 82, 58],⟨areaIndex (2,3,8),true,(57923/500000)⟩⟩, .regular ⟨.polynomial 13,[83, 108, 17, 82, 12, 79, 67],⟨areaIndex (5,8,9),true,(120041/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(120041/1000000)⟩, ⟨areaIndex (2,3,8),true,(57923/500000)⟩, ⟨areaIndex (0,3,8),true,(97127/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(68229/500000)⟩, ⟨areaIndex (1,3,7),true,(65743/500000)⟩, ⟨areaIndex (3,5,9),true,(123487/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(57309/500000)⟩, ⟨areaIndex (0,4,7),true,(118219/1000000)⟩, ⟨areaIndex (2,5,8),true,(319341/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(19847/62500)⟩, ⟨areaIndex (2,4,5),true,(162879/500000)⟩, ⟨areaIndex (2,3,4),true,(299467/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 14,[2, 6, 85],⟨areaIndex (0,3,4),true,(60949/200000)⟩⟩, .regular ⟨.polynomial 16,[2, 91, 86],⟨areaIndex (2,3,4),true,(150923/500000)⟩⟩,
   .regular ⟨.polynomial 17,[92, 5, 78],⟨areaIndex (2,4,9),true,(161229/500000)⟩⟩, .regular ⟨.polynomial 18,[83, 79, 3],⟨areaIndex (4,5,9),true,(306041/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[2],⟨areaIndex (2,4,5),false,(349077/500000)⟩⟩, .regular ⟨.polynomial 21,[15],⟨areaIndex (2,3,4),false,(337121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[80, 10, 120, 30, 118, 18, 93],⟨areaIndex (4,5,7),true,(71537/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[80, 107, 14, 31, 23, 112, 5],⟨areaIndex (2,3,7),true,(18753/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[81, 108, 15, 32, 23, 111, 98],⟨areaIndex (2,7,8),true,(29107/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[81, 1, 123, 127, 118, 17, 92],⟨areaIndex (5,7,8),true,(23281/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[38, 1, 33, 128, 23, 103, 91],⟨areaIndex (3,7,9),true,(15699/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,4, true⟩,[78, 0, 117, 125, 10, 29],⟨areaIndex (0,4,7),true,(23663/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(23663/200000)⟩, ⟨areaIndex (3,7,9),true,(15699/125000)⟩, ⟨areaIndex (5,7,8),true,(23281/200000)⟩,
   ⟨areaIndex (2,7,8),true,(29107/250000)⟩, ⟨areaIndex (2,3,7),true,(18753/125000)⟩, ⟨areaIndex (4,5,7),true,(71537/500000)⟩,
   ⟨areaIndex (2,3,4),false,(337121/500000)⟩, ⟨areaIndex (2,4,5),false,(349077/500000)⟩, ⟨areaIndex (4,5,9),true,(306041/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(161229/500000)⟩, ⟨areaIndex (2,3,4),true,(150923/500000)⟩, ⟨areaIndex (0,3,4),true,(60949/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[77, 5, 109, 112, 115, 102, 20],⟨areaIndex (2,7,8),true,(116869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 98, 103, 14, 117, 17, 113],⟨areaIndex (1,7,8),true,(24577/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[35, 4, 1, 102, 139, 137, 31],⟨areaIndex (0,1,7),true,(126883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[76, 95, 98, 100, 129, 3, 125],⟨areaIndex (0,7,8),true,(9703/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[77, 96, 99, 101, 55, 11],⟨areaIndex (2,5,8),false,(602557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,4, true⟩,[47, 92, 93, 95, 5, 35],⟨areaIndex (0,4,8),true,(14329/125000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 96],⟨areaIndex (0,4,9),true,(8711/12500)⟩⟩, .regular ⟨.polynomial 23,[4, 3, 5],⟨areaIndex (0,1,8),true,(322221/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[138, 134, 12],⟨areaIndex (0,2,3),true,(42003/125000)⟩⟩, .regular ⟨.polynomial 26,[23, 3, 106],⟨areaIndex (0,3,4),true,(304759/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[136, 128, 11],⟨areaIndex (0,3,9),true,(38949/125000)⟩⟩, .regular ⟨.polynomial 28,[123, 120, 16],⟨areaIndex (1,4,5),true,(164537/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(164537/500000)⟩, ⟨areaIndex (0,3,9),true,(38949/125000)⟩, ⟨areaIndex (0,3,4),true,(304759/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(42003/125000)⟩, ⟨areaIndex (0,1,8),true,(322221/1000000)⟩, ⟨areaIndex (0,4,9),true,(8711/12500)⟩,
   ⟨areaIndex (0,4,8),true,(14329/125000)⟩, ⟨areaIndex (2,5,8),false,(602557/1000000)⟩, ⟨areaIndex (0,7,8),true,(9703/100000)⟩,
   ⟨areaIndex (0,1,7),true,(126883/1000000)⟩, ⟨areaIndex (1,7,8),true,(24577/250000)⟩, ⟨areaIndex (2,7,8),true,(116869/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 30,[115, 112, 17],⟨areaIndex (2,4,5),true,(164537/500000)⟩⟩, .regular ⟨.polynomial 32,[113, 12, 15],⟨areaIndex (2,5,8),true,(163137/500000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 132, 140, 7, 93],⟨areaIndex (0,4,7),true,(23667/200000)⟩⟩, .regular ⟨.polynomial 33,[0, 103, 8, 105, 57],⟨areaIndex (0,4,8),true,(57329/500000)⟩⟩,
   .regular ⟨.polynomial 7,[115, 134, 24, 142, 112, 138, 87],⟨areaIndex (3,5,9),true,(124083/1000000)⟩⟩, .regular ⟨.polynomial 9,[27, 126, 116, 133, 123, 129, 24],⟨areaIndex (1,3,7),true,(6639/50000)⟩⟩,
   .regular ⟨.polynomial 11,[120, 1, 106, 124, 27, 113, 91],⟨areaIndex (2,8,9),true,(68667/500000)⟩⟩, .regular ⟨.polynomial 12,[143, 112, 139, 116, 12, 114, 91],⟨areaIndex (0,3,8),true,(19429/200000)⟩⟩,
   .regular ⟨.polynomial 34,[126, 108, 115, 29, 6, 116, 92],⟨areaIndex (2,3,8),true,(29287/250000)⟩⟩, .regular ⟨.polynomial 13,[117, 142, 14, 116, 10, 113, 101],⟨areaIndex (5,8,9),true,(12067/100000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 6, 119],⟨areaIndex (0,3,4),true,(304803/1000000)⟩⟩, .regular ⟨.polynomial 16,[2, 125, 120],⟨areaIndex (2,3,4),true,(75787/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(75787/250000)⟩, ⟨areaIndex (0,3,4),true,(304803/1000000)⟩, ⟨areaIndex (5,8,9),true,(12067/100000)⟩,
   ⟨areaIndex (2,3,8),true,(29287/250000)⟩, ⟨areaIndex (0,3,8),true,(19429/200000)⟩, ⟨areaIndex (2,8,9),true,(68667/500000)⟩,
   ⟨areaIndex (1,3,7),true,(6639/50000)⟩, ⟨areaIndex (3,5,9),true,(124083/1000000)⟩, ⟨areaIndex (0,4,8),true,(57329/500000)⟩,
   ⟨areaIndex (0,4,7),true,(23667/200000)⟩, ⟨areaIndex (2,5,8),true,(163137/500000)⟩, ⟨areaIndex (2,4,5),true,(164537/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 17,[126, 5, 112],⟨areaIndex (2,4,9),true,(161667/500000)⟩⟩, .regular ⟨.polynomial 18,[117, 113, 3],⟨areaIndex (4,5,9),true,(30667/100000)⟩⟩,
   .support 35 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [124, 32] ⟨areaIndex (2,4,7),true,(19023/200000)⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (2,4,5),false,(174213/250000)⟩⟩,
   .regular ⟨.polynomial 21,[15],⟨areaIndex (2,3,4),false,(335463/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[115, 11, 155, 26, 153, 17, 128],⟨areaIndex (4,5,7),true,(144739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[115, 142, 15, 27, 21, 147, 6],⟨areaIndex (2,3,7),true,(75971/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[115, 0, 157, 161, 152, 17, 126],⟨areaIndex (5,7,8),true,(58561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[72, 31, 28, 162, 21, 137, 125],⟨areaIndex (3,7,9),true,(126571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,4, true⟩,[112, 0, 151, 159, 10, 26],⟨areaIndex (0,4,7),true,(118341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[111, 4, 143, 146, 149, 136, 20],⟨areaIndex (2,7,8),true,(147/1250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 132, 137, 14, 151, 17, 147],⟨areaIndex (1,7,8),true,(49257/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(49257/500000)⟩, ⟨areaIndex (2,7,8),true,(147/1250)⟩, ⟨areaIndex (0,4,7),true,(118341/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(126571/1000000)⟩, ⟨areaIndex (5,7,8),true,(58561/500000)⟩, ⟨areaIndex (2,3,7),true,(75971/500000)⟩,
   ⟨areaIndex (4,5,7),true,(144739/1000000)⟩, ⟨areaIndex (2,3,4),false,(335463/500000)⟩, ⟨areaIndex (2,4,5),false,(174213/250000)⟩,
   ⟨areaIndex (2,4,7),true,(19023/200000)⟩, ⟨areaIndex (4,5,9),true,(30667/100000)⟩, ⟨areaIndex (2,4,9),true,(161667/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[31, 4, 1, 136, 173, 171, 28],⟨areaIndex (0,1,7),true,(64189/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[110, 129, 132, 134, 163, 3, 159],⟨areaIndex (0,7,8),true,(19407/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[111, 130, 133, 135, 89, 10],⟨areaIndex (2,5,8),false,(12047/20000)⟩⟩, .regular ⟨.polynomial 22,[1, 129],⟨areaIndex (0,4,9),true,(139377/200000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 2, 4],⟨areaIndex (0,1,8),true,(323927/1000000)⟩⟩, .regular ⟨.polynomial 24,[171, 167, 10],⟨areaIndex (0,2,3),true,(168971/500000)⟩⟩,
   .regular ⟨.polynomial 27,[168, 160, 9],⟨areaIndex (0,3,9),true,(312571/1000000)⟩⟩, .regular ⟨.polynomial 28,[155, 152, 13],⟨areaIndex (1,4,5),true,(330739/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[17, 144, 14],⟨areaIndex (2,4,5),true,(166427/500000)⟩⟩, .regular ⟨.polynomial 32,[145, 10, 13],⟨areaIndex (2,5,8),true,(163861/500000)⟩⟩,
   .regular ⟨.polynomial 33,[12, 134, 6, 136, 88],⟨areaIndex (0,4,8),true,(114659/1000000)⟩⟩, .regular ⟨.polynomial 7,[146, 165, 21, 173, 143, 169, 118],⟨areaIndex (3,5,9),true,(62099/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(62099/500000)⟩, ⟨areaIndex (0,4,8),true,(114659/1000000)⟩, ⟨areaIndex (2,5,8),true,(163861/500000)⟩,
   ⟨areaIndex (2,4,5),true,(166427/500000)⟩, ⟨areaIndex (1,4,5),true,(330739/1000000)⟩, ⟨areaIndex (0,3,9),true,(312571/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(168971/500000)⟩, ⟨areaIndex (0,1,8),true,(323927/1000000)⟩, ⟨areaIndex (0,4,9),true,(139377/200000)⟩,
   ⟨areaIndex (2,5,8),false,(12047/20000)⟩, ⟨areaIndex (0,7,8),true,(19407/200000)⟩, ⟨areaIndex (0,1,7),true,(64189/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 9,[24, 157, 147, 164, 154, 160, 20],⟨areaIndex (1,3,7),true,(66601/500000)⟩⟩, .regular ⟨.polynomial 11,[151, 1, 137, 155, 24, 144, 122],⟨areaIndex (2,8,9),true,(34373/250000)⟩⟩,
   .regular ⟨.polynomial 12,[174, 143, 170, 147, 10, 145, 122],⟨areaIndex (0,3,8),true,(48573/500000)⟩⟩, .regular ⟨.polynomial 34,[157, 139, 146, 26, 5, 147, 123],⟨areaIndex (2,3,8),true,(29351/250000)⟩⟩,
   .regular ⟨.polynomial 13,[148, 173, 12, 147, 9, 144, 132],⟨areaIndex (5,8,9),true,(120777/1000000)⟩⟩, .regular ⟨.polynomial 14,[2, 6, 150],⟨areaIndex (0,3,4),true,(60961/200000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 156, 151],⟨areaIndex (2,3,4),true,(75851/250000)⟩⟩, .regular ⟨.polynomial 17,[157, 5, 143],⟨areaIndex (2,4,9),true,(80873/250000)⟩⟩,
   .regular ⟨.polynomial 18,[148, 144, 3],⟨areaIndex (4,5,9),true,(306777/1000000)⟩⟩, .support 35 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [155, 28] ⟨areaIndex (2,4,7),true,(4801/50000)⟩,
   .regular ⟨.polynomial 21,[3],⟨areaIndex (2,4,5),false,(174149/250000)⟩⟩, .regular ⟨.polynomial 21,[14],⟨areaIndex (2,3,4),false,(333573/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(333573/500000)⟩, ⟨areaIndex (2,4,5),false,(174149/250000)⟩, ⟨areaIndex (2,4,7),true,(4801/50000)⟩,
   ⟨areaIndex (4,5,9),true,(306777/1000000)⟩, ⟨areaIndex (2,4,9),true,(80873/250000)⟩, ⟨areaIndex (2,3,4),true,(75851/250000)⟩,
   ⟨areaIndex (0,3,4),true,(60961/200000)⟩, ⟨areaIndex (5,8,9),true,(120777/1000000)⟩, ⟨areaIndex (2,3,8),true,(29351/250000)⟩,
   ⟨areaIndex (0,3,8),true,(48573/500000)⟩, ⟨areaIndex (2,8,9),true,(34373/250000)⟩, ⟨areaIndex (1,3,7),true,(66601/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[146, 11, 186, 23, 184, 16, 159],⟨areaIndex (4,5,7),true,(14523/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[146, 173, 27, 24, 19, 178, 6],⟨areaIndex (2,3,7),true,(15257/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[146, 0, 188, 192, 183, 16, 157],⟨areaIndex (5,7,8),true,(117271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[103, 28, 25, 193, 20, 168, 156],⟨areaIndex (3,7,9),true,(31733/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[141, 3, 173, 176, 179, 166, 18],⟨areaIndex (2,7,8),true,(117753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[5, 162, 167, 13, 181, 16, 177],⟨areaIndex (1,7,8),true,(24651/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[27, 3, 1, 166, 203, 201, 25],⟨areaIndex (0,1,7),true,(64327/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[140, 159, 162, 164, 118, 8],⟨areaIndex (2,5,8),false,(602309/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[1, 30, 2],⟨areaIndex (0,1,8),true,(324293/1000000)⟩⟩, .regular ⟨.polynomial 24,[199, 195, 7],⟨areaIndex (0,2,3),true,(33857/100000)⟩⟩,
   .regular ⟨.polynomial 27,[196, 188, 6],⟨areaIndex (0,3,9),true,(78233/250000)⟩⟩, .regular ⟨.polynomial 28,[183, 180, 10],⟨areaIndex (1,4,5),true,(33123/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(33123/100000)⟩, ⟨areaIndex (0,3,9),true,(78233/250000)⟩, ⟨areaIndex (0,2,3),true,(33857/100000)⟩,
   ⟨areaIndex (0,1,8),true,(324293/1000000)⟩, ⟨areaIndex (2,5,8),false,(602309/1000000)⟩, ⟨areaIndex (0,1,7),true,(64327/500000)⟩,
   ⟨areaIndex (1,7,8),true,(24651/250000)⟩, ⟨areaIndex (2,7,8),true,(117753/1000000)⟩, ⟨areaIndex (3,7,9),true,(31733/250000)⟩,
   ⟨areaIndex (5,7,8),true,(117271/1000000)⟩, ⟨areaIndex (2,3,7),true,(15257/100000)⟩, ⟨areaIndex (4,5,7),true,(14523/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 30,[14, 172, 11],⟨areaIndex (2,4,5),true,(1337/4000)⟩⟩, .regular ⟨.polynomial 32,[173, 8, 10],⟨areaIndex (2,5,8),true,(41003/125000)⟩⟩,
   .regular ⟨.polynomial 7,[173, 192, 17, 200, 170, 196, 145],⟨areaIndex (3,5,9),true,(62109/500000)⟩⟩, .regular ⟨.polynomial 9,[20, 184, 174, 191, 181, 187, 16],⟨areaIndex (1,3,7),true,(26657/200000)⟩⟩,
   .regular ⟨.polynomial 36,[22, 176, 174, 207, 202, 3, 127],⟨areaIndex (0,4,7),true,(118417/1000000)⟩⟩, .regular ⟨.polynomial 11,[179, 2, 165, 183, 21, 172, 150],⟨areaIndex (2,8,9),true,(1719/12500)⟩⟩,
   .regular ⟨.polynomial 34,[184, 166, 173, 22, 4, 174, 150],⟨areaIndex (2,3,8),true,(23491/200000)⟩⟩, .regular ⟨.polynomial 13,[175, 200, 39, 174, 8, 171, 159],⟨areaIndex (5,8,9),true,(120817/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 182, 177],⟨areaIndex (2,3,4),true,(60691/200000)⟩⟩, .regular ⟨.polynomial 17,[183, 3, 169],⟨areaIndex (2,4,9),true,(1011/3125)⟩⟩,
   .regular ⟨.polynomial 18,[174, 170, 2],⟨areaIndex (4,5,9),true,(306817/1000000)⟩⟩, .support 35 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [181, 23] ⟨areaIndex (2,4,7),true,(97051/1000000)⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(97051/1000000)⟩, ⟨areaIndex (4,5,9),true,(306817/1000000)⟩, ⟨areaIndex (2,4,9),true,(1011/3125)⟩,
   ⟨areaIndex (2,3,4),true,(60691/200000)⟩, ⟨areaIndex (5,8,9),true,(120817/1000000)⟩, ⟨areaIndex (2,3,8),true,(23491/200000)⟩,
   ⟨areaIndex (2,8,9),true,(1719/12500)⟩, ⟨areaIndex (0,4,7),true,(118417/1000000)⟩, ⟨areaIndex (1,3,7),true,(26657/200000)⟩,
   ⟨areaIndex (3,5,9),true,(62109/500000)⟩, ⟨areaIndex (2,5,8),true,(41003/125000)⟩, ⟨areaIndex (2,4,5),true,(1337/4000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 21,[3],⟨areaIndex (2,4,5),false,(139309/200000)⟩⟩, .regular ⟨.polynomial 21,[12],⟨areaIndex (2,3,4),false,(2663/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[172, 10, 212, 19, 210, 14, 185],⟨areaIndex (4,5,7),true,(7267/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[172, 199, 10, 20, 17, 204, 6],⟨areaIndex (2,3,7),true,(152717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[172, 0, 214, 218, 209, 14, 183],⟨areaIndex (5,7,8),true,(117303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[129, 24, 51, 219, 18, 194, 182],⟨areaIndex (3,7,9),true,(15879/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[167, 3, 199, 202, 205, 192, 16],⟨areaIndex (2,7,8),true,(23557/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[5, 188, 193, 12, 207, 15, 203],⟨areaIndex (1,7,8),true,(98627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[24, 3, 1, 192, 229, 227, 23],⟨areaIndex (0,1,7),true,(16089/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[166, 185, 188, 190, 219, 16, 215],⟨areaIndex (0,7,8),true,(97047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[167, 186, 189, 191, 145, 9],⟨areaIndex (2,5,8),false,(602301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,4, true⟩,[137, 182, 183, 185, 18, 55],⟨areaIndex (0,4,8),true,(11467/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(11467/100000)⟩, ⟨areaIndex (2,5,8),false,(602301/1000000)⟩, ⟨areaIndex (0,7,8),true,(97047/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(16089/125000)⟩, ⟨areaIndex (1,7,8),true,(98627/1000000)⟩, ⟨areaIndex (2,7,8),true,(23557/200000)⟩,
   ⟨areaIndex (3,7,9),true,(15879/125000)⟩, ⟨areaIndex (5,7,8),true,(117303/1000000)⟩, ⟨areaIndex (2,3,7),true,(152717/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(7267/50000)⟩, ⟨areaIndex (2,3,4),false,(2663/4000)⟩, ⟨areaIndex (2,4,5),false,(139309/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 22,[2, 186],⟨areaIndex (0,4,9),true,(696897/1000000)⟩⟩, .regular ⟨.polynomial 23,[4, 3, 5],⟨areaIndex (0,1,8),true,(162193/500000)⟩⟩,
   .regular ⟨.polynomial 24,[228, 224, 10],⟨areaIndex (0,2,3),true,(338717/1000000)⟩⟩, .regular ⟨.polynomial 26,[48, 3, 196],⟨areaIndex (0,3,4),true,(19051/62500)⟩⟩,
   .regular ⟨.polynomial 27,[226, 218, 10],⟨areaIndex (0,3,9),true,(39129/125000)⟩⟩, .regular ⟨.polynomial 28,[213, 210, 14],⟨areaIndex (1,4,5),true,(16567/50000)⟩⟩,
   .regular ⟨.polynomial 30,[18, 202, 15],⟨areaIndex (2,4,5),true,(335391/1000000)⟩⟩, .regular ⟨.polynomial 32,[203, 12, 14],⟨areaIndex (2,5,8),true,(41011/125000)⟩⟩,
   .regular ⟨.polynomial 7,[203, 222, 21, 230, 200, 226, 175],⟨areaIndex (3,5,9),true,(4969/40000)⟩⟩, .regular ⟨.polynomial 9,[24, 214, 204, 221, 211, 217, 20],⟨areaIndex (1,3,7),true,(66651/500000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 206, 204, 237, 232, 3, 157],⟨areaIndex (0,4,7),true,(59283/500000)⟩⟩, .regular ⟨.polynomial 11,[209, 2, 195, 213, 25, 202, 180],⟨areaIndex (2,8,9),true,(5501/40000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(5501/40000)⟩, ⟨areaIndex (0,4,7),true,(59283/500000)⟩, ⟨areaIndex (1,3,7),true,(66651/500000)⟩,
   ⟨areaIndex (3,5,9),true,(4969/40000)⟩, ⟨areaIndex (2,5,8),true,(41011/125000)⟩, ⟨areaIndex (2,4,5),true,(335391/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(16567/50000)⟩, ⟨areaIndex (0,3,9),true,(39129/125000)⟩, ⟨areaIndex (0,3,4),true,(19051/62500)⟩,
   ⟨areaIndex (0,2,3),true,(338717/1000000)⟩, ⟨areaIndex (0,1,8),true,(162193/500000)⟩, ⟨areaIndex (0,4,9),true,(696897/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 12,[232, 201, 228, 205, 11, 203, 180],⟨areaIndex (0,3,8),true,(97147/1000000)⟩⟩, .regular ⟨.polynomial 34,[215, 197, 204, 27, 5, 205, 181],⟨areaIndex (2,3,8),true,(23493/200000)⟩⟩,
   .regular ⟨.polynomial 16,[0, 212, 207],⟨areaIndex (2,3,4),true,(60693/200000)⟩⟩, .regular ⟨.polynomial 17,[213, 3, 199],⟨areaIndex (2,4,9),true,(12941/40000)⟩⟩,
   .support 35 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [210, 26] ⟨areaIndex (2,4,7),true,(97431/1000000)⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,4,5),false,(139307/200000)⟩⟩,
   .regular ⟨.polynomial 21,[11],⟨areaIndex (2,3,4),false,(664609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[201, 9, 241, 22, 239, 13, 214],⟨areaIndex (4,5,7),true,(36341/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[201, 228, 9, 23, 17, 233, 5],⟨areaIndex (2,3,7),true,(611/4000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[201, 0, 243, 247, 238, 13, 212],⟨areaIndex (5,7,8),true,(117309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[158, 27, 24, 248, 17, 223, 211],⟨areaIndex (3,7,9),true,(127057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[196, 3, 228, 231, 234, 221, 15],⟨areaIndex (2,7,8),true,(117791/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(117791/1000000)⟩, ⟨areaIndex (3,7,9),true,(127057/1000000)⟩, ⟨areaIndex (5,7,8),true,(117309/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(611/4000)⟩, ⟨areaIndex (4,5,7),true,(36341/250000)⟩, ⟨areaIndex (2,3,4),false,(664609/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(139307/200000)⟩, ⟨areaIndex (2,4,7),true,(97431/1000000)⟩, ⟨areaIndex (2,4,9),true,(12941/40000)⟩,
   ⟨areaIndex (2,3,4),true,(60693/200000)⟩, ⟨areaIndex (2,3,8),true,(23493/200000)⟩, ⟨areaIndex (0,3,8),true,(97147/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[5, 217, 222, 10, 236, 14, 232],⟨areaIndex (1,7,8),true,(98639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[26, 3, 1, 221, 258, 256, 23],⟨areaIndex (0,1,7),true,(128727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[195, 214, 217, 219, 248, 15, 244],⟨areaIndex (0,7,8),true,(9707/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[196, 215, 218, 220, 174, 9],⟨areaIndex (2,5,8),false,(602299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,4, true⟩,[166, 211, 212, 214, 17, 27],⟨areaIndex (0,4,8),true,(28673/250000)⟩⟩, .regular ⟨.polynomial 23,[3, 2, 4],⟨areaIndex (0,1,8),true,(81109/250000)⟩⟩,
   .regular ⟨.polynomial 24,[256, 252, 9],⟨areaIndex (0,2,3),true,(271/800)⟩⟩, .regular ⟨.polynomial 26,[18, 2, 224],⟨areaIndex (0,3,4),true,(304839/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[254, 246, 9],⟨areaIndex (0,3,9),true,(313057/1000000)⟩⟩, .regular ⟨.polynomial 28,[241, 238, 13],⟨areaIndex (1,4,5),true,(82841/250000)⟩⟩,
   .regular ⟨.polynomial 30,[17, 230, 14],⟨areaIndex (2,4,5),true,(67159/200000)⟩⟩, .regular ⟨.polynomial 32,[231, 11, 13],⟨areaIndex (2,5,8),true,(3281/10000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(3281/10000)⟩, ⟨areaIndex (2,4,5),true,(67159/200000)⟩, ⟨areaIndex (1,4,5),true,(82841/250000)⟩,
   ⟨areaIndex (0,3,9),true,(313057/1000000)⟩, ⟨areaIndex (0,3,4),true,(304839/1000000)⟩, ⟨areaIndex (0,2,3),true,(271/800)⟩,
   ⟨areaIndex (0,1,8),true,(81109/250000)⟩, ⟨areaIndex (0,4,8),true,(28673/250000)⟩, ⟨areaIndex (2,5,8),false,(602299/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(9707/100000)⟩, ⟨areaIndex (0,1,7),true,(128727/1000000)⟩, ⟨areaIndex (1,7,8),true,(98639/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 9,[21, 241, 231, 248, 238, 244, 18],⟨areaIndex (1,3,7),true,(26661/200000)⟩⟩, .regular ⟨.polynomial 36,[5, 233, 231, 264, 259, 2, 184],⟨areaIndex (0,4,7),true,(118621/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[240, 222, 229, 22, 2, 230, 206],⟨areaIndex (2,3,8),true,(117467/1000000)⟩⟩, .regular ⟨.polynomial 16,[0, 237, 232],⟨areaIndex (2,3,4),true,(303467/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[0],⟨areaIndex (2,4,5),false,(696533/1000000)⟩⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (2,3,4),false,(132841/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[224, 5, 264, 16, 262, 8, 237],⟨areaIndex (4,5,7),true,(14537/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[224, 251, 5, 17, 12, 256, 3],⟨areaIndex (2,3,7),true,(76379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[224, 0, 266, 270, 261, 8, 235],⟨areaIndex (5,7,8),true,(11731/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[181, 21, 18, 271, 12, 246, 234],⟨areaIndex (3,7,9),true,(127063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[219, 3, 251, 254, 257, 244, 10],⟨areaIndex (2,7,8),true,(117793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[19, 2, 0, 243, 280, 278, 17],⟨areaIndex (0,1,7),true,(25747/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(25747/200000)⟩, ⟨areaIndex (2,7,8),true,(117793/1000000)⟩, ⟨areaIndex (3,7,9),true,(127063/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(11731/100000)⟩, ⟨areaIndex (2,3,7),true,(76379/500000)⟩, ⟨areaIndex (4,5,7),true,(14537/100000)⟩,
   ⟨areaIndex (2,3,4),false,(132841/200000)⟩, ⟨areaIndex (2,4,5),false,(696533/1000000)⟩, ⟨areaIndex (2,3,4),true,(303467/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(117467/1000000)⟩, ⟨areaIndex (0,4,7),true,(118621/1000000)⟩, ⟨areaIndex (1,3,7),true,(26661/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[217, 236, 239, 241, 270, 10, 266],⟨areaIndex (0,7,8),true,(97079/1000000)⟩⟩, .regular ⟨.polynomial 27,[271, 263, 3],⟨areaIndex (0,3,9),true,(313063/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[258, 255, 7],⟨areaIndex (1,4,5),true,(33137/100000)⟩⟩, .regular ⟨.polynomial 9,[11, 256, 246, 263, 253, 259, 10],⟨areaIndex (1,3,7),true,(66653/500000)⟩⟩,
   .support 35 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [246, 10] ⟨areaIndex (2,4,7),true,(97853/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[235, 1, 275, 5, 273, 2, 248],⟨areaIndex (4,5,7),true,(36343/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[190, 7, 5, 280, 4, 255, 243],⟨areaIndex (3,7,9),true,(15883/125000)⟩⟩, .regular ⟨.polynomial 27,[277, 269, 0],⟨areaIndex (0,3,9),true,(39133/125000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 252, 2],⟨areaIndex (2,4,5),true,(13449/40000)⟩⟩, .regular ⟨.polynomial 21,[0],⟨areaIndex (2,3,4),false,(26551/40000)⟩⟩,
   .support 35 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [252, 0] ⟨areaIndex (2,4,7),true,(9797/100000)⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(9797/100000)⟩, ⟨areaIndex (2,3,4),false,(26551/40000)⟩, ⟨areaIndex (2,4,5),true,(13449/40000)⟩,
   ⟨areaIndex (0,3,9),true,(39133/125000)⟩, ⟨areaIndex (3,7,9),true,(15883/125000)⟩, ⟨areaIndex (4,5,7),true,(36343/250000)⟩,
   ⟨areaIndex (2,4,7),true,(97853/1000000)⟩, ⟨areaIndex (1,3,7),true,(66653/500000)⟩, ⟨areaIndex (1,4,5),true,(33137/100000)⟩,
   ⟨areaIndex (0,3,9),true,(313063/1000000)⟩, ⟨areaIndex (0,7,8),true,(97079/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(39133/125000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(9797/100000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state18.contains) = true := by decide +kernel
  intro e he
  exact hb19 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmppStage0
