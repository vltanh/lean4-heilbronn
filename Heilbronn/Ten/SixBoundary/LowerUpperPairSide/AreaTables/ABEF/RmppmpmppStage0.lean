module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmpmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(34153/50000)), ((105659/1000000),(589857/1000000)), ((93/250),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(881867/1000000)), ((436751/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(788867/1000000)), ((119811/1000000),(355587/500000)), ((229099/1000000),(907/1000)), ((140327/500000),(442847/500000)), ((557493/1000000),(1)), ((119813/1000000),(119149/157000))]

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
   Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(130330263809/157000000000)⟩, ⟨areaIndex (2,4,5),false,(881867/1000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (1,4,9),false,(894341/1000000)⟩, ⟨areaIndex (1,4,5),false,(881867/1000000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩,
   ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩, ⟨areaIndex (0,3,9),false,(787187/1000000)⟩, ⟨areaIndex (0,3,5),false,(880189/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,8),false,(399115828839/500000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881867/1000000)⟩, ⟨areaIndex (0,2,3),false,(44027264799/50000000000)⟩, ⟨areaIndex (0,1,8),false,(369530251669/500000000000)⟩,
   ⟨areaIndex (0,1,5),false,(519185642973/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(3946586753/5000000000)⟩, ⟨areaIndex (0,1,3),false,(40757628829/50000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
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
  exact ⟨box_seed hbox hs (2,4,9) false false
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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (990173713/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880189/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (399115828839/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (44027264799/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (369530251669/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (519185642973/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (3946586753/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (40757628829/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,3,4,7,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 3 1 4 5 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 4 2 3 5 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 5 1 3 4 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 4 7 1 2 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,1,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,2,3,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,4,5,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,4,8,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,3,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,4,5,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,2,8) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,3,4) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,3,5) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,3,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (1,3,4) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (0,1,4) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,4,5) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 2 4 3 5 7 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (3,5,7,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,3,4) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,4,5) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 50, 21],⟨areaIndex (0,4,7),false,(508189/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 50, 21],⟨areaIndex (0,4,8),false,(508189/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[71, 56, 70, 62, 14],⟨areaIndex (0,1,9),true,(10261/100000)⟩⟩, .regular ⟨.polynomial 3,[62, 53, 60, 57, 10],⟨areaIndex (0,4,7),true,(14369/125000)⟩⟩,
   .regular ⟨.polynomial 4,[68, 30, 60, 39, 12],⟨areaIndex (2,3,8),true,(51403/500000)⟩⟩, .regular ⟨.polynomial 5,[68, 25, 59, 38, 5],⟨areaIndex (0,4,8),true,(21801/200000)⟩⟩,
   .regular ⟨.polynomial 6,[52, 33, 47, 38, 8],⟨areaIndex (1,5,7),true,(93731/1000000)⟩⟩, .regular ⟨.polynomial 7,[64, 28, 57, 37, 6],⟨areaIndex (3,7,9),true,(20423/200000)⟩⟩,
   .regular ⟨.polynomial 8,[73, 28, 57, 45, 6],⟨areaIndex (1,8,9),true,(20423/200000)⟩⟩, .regular ⟨.polynomial 9,[48, 66, 2, 68, 47, 67, 26],⟨areaIndex (4,5,7),true,(47871/500000)⟩⟩,
   .regular ⟨.polynomial 10,[45, 48, 37, 57, 42, 52, 14],⟨areaIndex (2,3,7),true,(132033/1000000)⟩⟩, .regular ⟨.polynomial 11,[53, 43, 41, 57, 49, 46, 12],⟨areaIndex (1,3,7),true,(132033/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(132033/1000000)⟩, ⟨areaIndex (2,3,7),true,(132033/1000000)⟩, ⟨areaIndex (4,5,7),true,(47871/500000)⟩,
   ⟨areaIndex (1,8,9),true,(20423/200000)⟩, ⟨areaIndex (3,7,9),true,(20423/200000)⟩, ⟨areaIndex (1,5,7),true,(93731/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(21801/200000)⟩, ⟨areaIndex (2,3,8),true,(51403/500000)⟩, ⟨areaIndex (0,4,7),true,(14369/125000)⟩,
   ⟨areaIndex (0,1,9),true,(10261/100000)⟩, ⟨areaIndex (0,4,8),false,(508189/1000000)⟩, ⟨areaIndex (0,4,7),false,(508189/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[60, 2, 47, 50, 58, 42, 17],⟨areaIndex (2,4,7),true,(100379/1000000)⟩⟩, .regular ⟨.polynomial 13,[79, 9, 51],⟨areaIndex (0,1,4),true,(37619/125000)⟩⟩,
   .regular ⟨.polynomial 14,[76, 71, 3],⟨areaIndex (0,2,3),true,(318033/1000000)⟩⟩, .regular ⟨.polynomial 15,[71, 9, 44],⟨areaIndex (0,3,4),true,(59001/200000)⟩⟩,
   .regular ⟨.polynomial 16,[73, 66, 8],⟨areaIndex (0,3,9),true,(57623/200000)⟩⟩, .regular ⟨.polynomial 17,[55, 10, 7],⟨areaIndex (1,4,5),true,(282473/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[55, 9, 38],⟨areaIndex (1,4,9),true,(57623/200000)⟩⟩, .regular ⟨.polynomial 19,[14, 52, 48],⟨areaIndex (2,3,4),true,(144403/500000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 52, 10],⟨areaIndex (2,4,5),true,(289121/1000000)⟩⟩, .regular ⟨.polynomial 21,[52],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 21,[57],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (2,4,5),false,(355597/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(355597/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,4,5),true,(289121/1000000)⟩, ⟨areaIndex (2,3,4),true,(144403/500000)⟩, ⟨areaIndex (1,4,9),true,(57623/200000)⟩,
   ⟨areaIndex (1,4,5),true,(282473/1000000)⟩, ⟨areaIndex (0,3,9),true,(57623/200000)⟩, ⟨areaIndex (0,3,4),true,(59001/200000)⟩,
   ⟨areaIndex (0,2,3),true,(318033/1000000)⟩, ⟨areaIndex (0,1,4),true,(37619/125000)⟩, ⟨areaIndex (2,4,7),true,(100379/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[3],⟨areaIndex (2,3,4),false,(710879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[41, 63, 21, 91, 86, 69, 58],⟨areaIndex (2,7,8),true,(22983/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[40, 62, 77, 92, 81, 8, 49],⟨areaIndex (4,5,7),true,(58421/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[38, 1, 78, 89, 10, 61, 51],⟨areaIndex (3,7,9),true,(121089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[37, 57, 22, 84, 25, 68, 9],⟨areaIndex (1,8,9),true,(28857/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[37, 55, 81, 85, 46, 44],⟨areaIndex (0,1,8),false,(697753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[38, 56, 82, 86, 15, 65],⟨areaIndex (2,3,8),true,(10693/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,4, true⟩,[38, 3, 81, 88, 15, 85],⟨areaIndex (0,4,7),true,(116843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,9, false⟩,[39, 4, 82, 89, 38, 60],⟨areaIndex (4,7,9),false,(661227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[37, 6, 26, 71, 81, 13, 68],⟨areaIndex (2,3,7),true,(177191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[37, 54, 5, 71, 103, 46, 44],⟨areaIndex (0,2,8),false,(380479/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[10, 64, 68, 4, 80, 23, 73],⟨areaIndex (1,7,8),true,(49053/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(49053/500000)⟩, ⟨areaIndex (0,2,8),false,(380479/500000)⟩, ⟨areaIndex (2,3,7),true,(177191/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(661227/1000000)⟩, ⟨areaIndex (0,4,7),true,(116843/1000000)⟩, ⟨areaIndex (2,3,8),true,(10693/100000)⟩,
   ⟨areaIndex (0,1,8),false,(697753/1000000)⟩, ⟨areaIndex (1,8,9),true,(28857/250000)⟩, ⟨areaIndex (3,7,9),true,(121089/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(58421/500000)⟩, ⟨areaIndex (2,7,8),true,(22983/200000)⟩, ⟨areaIndex (2,3,4),false,(710879/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[14, 63, 68, 2, 11, 13],⟨areaIndex (3,4,7),false,(139723/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[15, 64, 69, 3, 15],⟨areaIndex (3,5,7),false,(636809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[14, 11, 70, 25, 107, 24, 105],⟨areaIndex (0,1,7),true,(120193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 61, 64, 68, 97, 94, 92],⟨areaIndex (0,5,8),true,(2479/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[2, 59, 65, 66, 81, 28],⟨areaIndex (1,3,8),true,(60317/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,4, true⟩,[8, 59, 61, 63, 9, 95],⟨areaIndex (0,4,8),true,(114043/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[6, 67],⟨areaIndex (1,3,5),true,(174489/250000)⟩⟩, .regular ⟨.polynomial 24,[17, 68],⟨areaIndex (2,3,5),true,(142953/200000)⟩⟩,
   .regular ⟨.polynomial 25,[106, 95, 18],⟨areaIndex (0,2,8),true,(60183/200000)⟩⟩, .regular ⟨.polynomial 26,[101, 3, 74],⟨areaIndex (0,3,4),true,(300043/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[102, 6, 72],⟨areaIndex (0,3,5),true,(6199/20000)⟩⟩, .regular ⟨.polynomial 28,[104, 97, 19],⟨areaIndex (0,3,9),true,(307089/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(307089/1000000)⟩, ⟨areaIndex (0,3,5),true,(6199/20000)⟩, ⟨areaIndex (0,3,4),true,(300043/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(60183/200000)⟩, ⟨areaIndex (2,3,5),true,(142953/200000)⟩, ⟨areaIndex (1,3,5),true,(174489/250000)⟩,
   ⟨areaIndex (0,4,8),true,(114043/1000000)⟩, ⟨areaIndex (1,3,8),true,(60317/500000)⟩, ⟨areaIndex (0,5,8),true,(2479/20000)⟩,
   ⟨areaIndex (0,1,7),true,(120193/1000000)⟩, ⟨areaIndex (3,5,7),false,(636809/1000000)⟩, ⟨areaIndex (3,4,7),false,(139723/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[7, 85, 77],⟨areaIndex (1,3,4),true,(153317/500000)⟩⟩, .regular ⟨.polynomial 3,[3, 99, 106, 103, 56],⟨areaIndex (0,4,7),true,(58719/500000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 75, 16, 76, 12],⟨areaIndex (2,3,8),true,(130261/1000000)⟩⟩, .regular ⟨.polynomial 31,[1, 71, 105, 73, 18],⟨areaIndex (0,4,8),true,(57063/500000)⟩⟩,
   .regular ⟨.polynomial 6,[98, 79, 9, 84, 30],⟨areaIndex (1,5,7),true,(25043/250000)⟩⟩, .regular ⟨.polynomial 11,[4, 85, 83, 99, 91, 9, 29],⟨areaIndex (1,3,7),true,(170047/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[102, 27, 10, 92, 100, 84, 59],⟨areaIndex (2,4,7),true,(104311/1000000)⟩⟩, .regular ⟨.polynomial 13,[16, 5, 93],⟨areaIndex (0,1,4),true,(330631/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[112, 4, 85],⟨areaIndex (0,3,4),true,(150063/500000)⟩⟩, .regular ⟨.polynomial 17,[95, 4, 30],⟨areaIndex (1,4,5),true,(155007/500000)⟩⟩,
   .regular ⟨.polynomial 19,[7, 91, 87],⟨areaIndex (2,3,4),true,(316261/1000000)⟩⟩, .regular ⟨.polynomial 20,[4, 91, 32],⟨areaIndex (2,4,5),true,(314153/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(314153/1000000)⟩, ⟨areaIndex (2,3,4),true,(316261/1000000)⟩, ⟨areaIndex (1,4,5),true,(155007/500000)⟩,
   ⟨areaIndex (0,3,4),true,(150063/500000)⟩, ⟨areaIndex (0,1,4),true,(330631/1000000)⟩, ⟨areaIndex (2,4,7),true,(104311/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(170047/1000000)⟩, ⟨areaIndex (1,5,7),true,(25043/250000)⟩, ⟨areaIndex (0,4,8),true,(57063/500000)⟩,
   ⟨areaIndex (2,3,8),true,(130261/1000000)⟩, ⟨areaIndex (0,4,7),true,(58719/500000)⟩, ⟨areaIndex (1,3,4),true,(153317/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 21,[16],⟨areaIndex (3,4,5),false,(57047/200000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,4,5),false,(683739/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,4),false,(685847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[79, 101, 13, 24, 18, 107, 96],⟨areaIndex (2,7,8),true,(117497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[34, 28, 115, 25, 119, 6, 87],⟨areaIndex (4,5,7),true,(30481/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[30, 1, 116, 127, 17, 99, 89],⟨areaIndex (3,7,9),true,(15757/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,4, true⟩,[73, 0, 116, 123, 9, 120],⟨areaIndex (0,4,7),true,(14681/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[71, 2, 14, 105, 115, 8, 23],⟨areaIndex (2,3,7),true,(18393/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[5, 97, 101, 17, 113, 14, 106],⟨areaIndex (1,7,8),true,(103447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[47, 96, 101, 1, 47],⟨areaIndex (3,5,7),false,(63007/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[8, 5, 102, 15, 139, 14, 137],⟨areaIndex (0,1,7),true,(125321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 6, 103, 16, 8, 10],⟨areaIndex (3,4,7),false,(132861/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(132861/250000)⟩, ⟨areaIndex (0,1,7),true,(125321/1000000)⟩, ⟨areaIndex (3,5,7),false,(63007/100000)⟩,
   ⟨areaIndex (1,7,8),true,(103447/1000000)⟩, ⟨areaIndex (2,3,7),true,(18393/100000)⟩, ⟨areaIndex (0,4,7),true,(14681/125000)⟩,
   ⟨areaIndex (3,7,9),true,(15757/125000)⟩, ⟨areaIndex (4,5,7),true,(30481/250000)⟩, ⟨areaIndex (2,7,8),true,(117497/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(685847/1000000)⟩, ⟨areaIndex (2,4,5),false,(683739/1000000)⟩, ⟨areaIndex (3,4,5),false,(57047/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 94, 97, 101, 25, 127, 125],⟨areaIndex (0,5,8),true,(26193/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[3, 92, 98, 99, 30, 19],⟨areaIndex (1,3,8),true,(128119/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 99],⟨areaIndex (1,3,5),true,(703297/1000000)⟩⟩, .regular ⟨.polynomial 24,[11, 100],⟨areaIndex (2,3,5),true,(717347/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 9, 114],⟨areaIndex (0,1,4),true,(335769/1000000)⟩⟩, .regular ⟨.polynomial 25,[139, 128, 13],⟨areaIndex (0,2,8),true,(303497/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[134, 5, 104],⟨areaIndex (0,3,5),true,(63393/200000)⟩⟩, .regular ⟨.polynomial 28,[136, 129, 13],⟨areaIndex (0,3,9),true,(39007/125000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 117, 109],⟨areaIndex (1,3,4),true,(314119/1000000)⟩⟩, .regular ⟨.polynomial 33,[26, 113, 16],⟨areaIndex (2,4,5),true,(63847/200000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 107, 14, 108, 12],⟨areaIndex (2,3,8),true,(13303/100000)⟩⟩, .regular ⟨.polynomial 6,[129, 110, 8, 115, 61],⟨areaIndex (1,5,7),true,(1259/12500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(1259/12500)⟩, ⟨areaIndex (2,3,8),true,(13303/100000)⟩, ⟨areaIndex (2,4,5),true,(63847/200000)⟩,
   ⟨areaIndex (1,3,4),true,(314119/1000000)⟩, ⟨areaIndex (0,3,9),true,(39007/125000)⟩, ⟨areaIndex (0,3,5),true,(63393/200000)⟩,
   ⟨areaIndex (0,2,8),true,(303497/1000000)⟩, ⟨areaIndex (0,1,4),true,(335769/1000000)⟩, ⟨areaIndex (2,3,5),true,(717347/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(703297/1000000)⟩, ⟨areaIndex (1,3,8),true,(128119/1000000)⟩, ⟨areaIndex (0,5,8),true,(26193/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 34,[111, 117, 109, 2, 110, 29, 21],⟨areaIndex (5,7,8),true,(2977/31250)⟩⟩, .regular ⟨.polynomial 11,[4, 117, 115, 131, 123, 9, 23],⟨areaIndex (1,3,7),true,(35649/200000)⟩⟩,
   .regular ⟨.polynomial 12,[134, 21, 10, 124, 132, 116, 91],⟨areaIndex (2,4,7),true,(105031/1000000)⟩⟩, .regular ⟨.polynomial 17,[125, 3, 22],⟨areaIndex (1,4,5),true,(78911/250000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 121, 117],⟨areaIndex (2,3,4),true,(31903/100000)⟩⟩, .regular ⟨.polynomial 20,[2, 121, 24],⟨areaIndex (2,4,5),true,(63991/200000)⟩⟩,
   .regular ⟨.polynomial 35,[116, 115, 5],⟨areaIndex (3,5,7),true,(17579/62500)⟩⟩, .regular ⟨.polynomial 21,[15],⟨areaIndex (3,4,5),false,(282653/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (2,4,5),false,(68097/100000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (2,3,4),false,(136009/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[110, 132, 27, 23, 16, 138, 127],⟨areaIndex (2,7,8),true,(117801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[65, 26, 146, 24, 150, 7, 118],⟨areaIndex (4,5,7),true,(4907/40000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(4907/40000)⟩, ⟨areaIndex (2,7,8),true,(117801/1000000)⟩, ⟨areaIndex (2,3,4),false,(136009/200000)⟩,
   ⟨areaIndex (2,4,5),false,(68097/100000)⟩, ⟨areaIndex (3,4,5),false,(282653/1000000)⟩, ⟨areaIndex (3,5,7),true,(17579/62500)⟩,
   ⟨areaIndex (2,4,5),true,(63991/200000)⟩, ⟨areaIndex (2,3,4),true,(31903/100000)⟩, ⟨areaIndex (1,4,5),true,(78911/250000)⟩,
   ⟨areaIndex (2,4,7),true,(105031/1000000)⟩, ⟨areaIndex (1,3,7),true,(35649/200000)⟩, ⟨areaIndex (5,7,8),true,(2977/31250)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[61, 1, 147, 158, 16, 130, 120],⟨areaIndex (3,7,9),true,(126911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[101, 1, 13, 135, 145, 8, 21],⟨areaIndex (2,3,7),true,(184657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[4, 127, 131, 15, 143, 12, 136],⟨areaIndex (1,7,8),true,(104657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[77, 8, 131, 1, 77],⟨areaIndex (3,5,7),false,(629343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[7, 4, 132, 13, 169, 23, 167],⟨areaIndex (0,1,7),true,(63077/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[8, 5, 133, 14, 7, 9],⟨areaIndex (3,4,7),false,(525879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 124, 127, 131, 23, 157, 155],⟨areaIndex (0,5,8),true,(132607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[3, 18, 128, 129, 28, 17],⟨areaIndex (1,3,8),true,(32567/250000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 129],⟨areaIndex (1,3,5),true,(704507/1000000)⟩⟩, .regular ⟨.polynomial 24,[10, 130],⟨areaIndex (2,3,5),true,(717651/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 39, 144],⟨areaIndex (0,1,4),true,(168301/500000)⟩⟩, .regular ⟨.polynomial 25,[169, 158, 12],⟨areaIndex (0,2,8),true,(303801/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(303801/1000000)⟩, ⟨areaIndex (0,1,4),true,(168301/500000)⟩, ⟨areaIndex (2,3,5),true,(717651/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(704507/1000000)⟩, ⟨areaIndex (1,3,8),true,(32567/250000)⟩, ⟨areaIndex (0,5,8),true,(132607/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(525879/1000000)⟩, ⟨areaIndex (0,1,7),true,(63077/500000)⟩, ⟨areaIndex (3,5,7),false,(629343/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(104657/1000000)⟩, ⟨areaIndex (2,3,7),true,(184657/1000000)⟩, ⟨areaIndex (3,7,9),true,(126911/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 27,[164, 5, 134],⟨areaIndex (0,3,5),true,(318607/1000000)⟩⟩, .regular ⟨.polynomial 28,[166, 159, 12],⟨areaIndex (0,3,9),true,(312911/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 147, 139],⟨areaIndex (1,3,4),true,(79067/250000)⟩⟩, .regular ⟨.polynomial 33,[24, 143, 15],⟨areaIndex (2,4,5),true,(160353/500000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 137, 14, 138, 12],⟨areaIndex (2,3,8),true,(16667/125000)⟩⟩, .regular ⟨.polynomial 6,[159, 22, 8, 145, 91],⟨areaIndex (1,5,7),true,(25269/250000)⟩⟩,
   .regular ⟨.polynomial 34,[23, 147, 139, 2, 140, 27, 20],⟨areaIndex (5,7,8),true,(48343/500000)⟩⟩, .regular ⟨.polynomial 11,[4, 147, 145, 161, 153, 9, 22],⟨areaIndex (1,3,7),true,(35861/200000)⟩⟩,
   .regular ⟨.polynomial 12,[164, 20, 10, 154, 162, 146, 121],⟨areaIndex (2,4,7),true,(10513/100000)⟩⟩, .regular ⟨.polynomial 17,[155, 3, 21],⟨areaIndex (1,4,5),true,(316751/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 151, 147],⟨areaIndex (2,3,4),true,(39917/125000)⟩⟩, .regular ⟨.polynomial 20,[2, 151, 23],⟨areaIndex (2,4,5),true,(64161/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(64161/200000)⟩, ⟨areaIndex (2,3,4),true,(39917/125000)⟩, ⟨areaIndex (1,4,5),true,(316751/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(10513/100000)⟩, ⟨areaIndex (1,3,7),true,(35861/200000)⟩, ⟨areaIndex (5,7,8),true,(48343/500000)⟩,
   ⟨areaIndex (1,5,7),true,(25269/250000)⟩, ⟨areaIndex (2,3,8),true,(16667/125000)⟩, ⟨areaIndex (2,4,5),true,(160353/500000)⟩,
   ⟨areaIndex (1,3,4),true,(79067/250000)⟩, ⟨areaIndex (0,3,9),true,(312911/1000000)⟩, ⟨areaIndex (0,3,5),true,(318607/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 35,[146, 145, 5],⟨areaIndex (3,5,7),true,(141343/500000)⟩⟩, .regular ⟨.polynomial 21,[15],⟨areaIndex (3,4,5),false,(282349/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (2,4,5),false,(85083/125000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (2,3,4),false,(135839/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[140, 162, 57, 23, 16, 168, 157],⟨areaIndex (2,7,8),true,(117837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[95, 26, 176, 24, 180, 7, 148],⟨areaIndex (4,5,7),true,(61411/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[91, 1, 177, 188, 16, 160, 150],⟨areaIndex (3,7,9),true,(127053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[131, 1, 13, 165, 175, 8, 21],⟨areaIndex (2,3,7),true,(11551/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[4, 157, 161, 15, 141, 140],⟨areaIndex (0,2,8),false,(152187/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[5, 158, 162, 16, 174, 13, 167],⟨areaIndex (1,7,8),true,(104817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[108, 9, 162, 2, 108],⟨areaIndex (3,5,7),false,(9831/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[8, 5, 163, 14, 200, 24, 198],⟨areaIndex (0,1,7),true,(126283/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(126283/1000000)⟩, ⟨areaIndex (3,5,7),false,(9831/15625)⟩, ⟨areaIndex (1,7,8),true,(104817/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(152187/200000)⟩, ⟨areaIndex (2,3,7),true,(11551/62500)⟩, ⟨areaIndex (3,7,9),true,(127053/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(61411/500000)⟩, ⟨areaIndex (2,7,8),true,(117837/1000000)⟩, ⟨areaIndex (2,3,4),false,(135839/200000)⟩,
   ⟨areaIndex (2,4,5),false,(85083/125000)⟩, ⟨areaIndex (3,4,5),false,(282349/1000000)⟩, ⟨areaIndex (3,5,7),true,(141343/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 6, 164, 15, 8, 10],⟨areaIndex (3,4,7),false,(525103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 155, 158, 162, 24, 188, 186],⟨areaIndex (0,5,8),true,(33239/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[3, 19, 159, 160, 29, 18],⟨areaIndex (1,3,8),true,(32659/250000)⟩⟩, .regular ⟨.polynomial 23,[5, 160],⟨areaIndex (1,3,5),true,(704667/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[11, 161],⟨areaIndex (2,3,5),true,(717687/1000000)⟩⟩, .regular ⟨.polynomial 32,[5, 70, 175],⟨areaIndex (0,1,4),true,(336731/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[200, 189, 13],⟨areaIndex (0,2,8),true,(303837/1000000)⟩⟩, .regular ⟨.polynomial 27,[195, 5, 165],⟨areaIndex (0,3,5),true,(79739/250000)⟩⟩,
   .regular ⟨.polynomial 28,[197, 190, 13],⟨areaIndex (0,3,9),true,(313053/1000000)⟩⟩, .regular ⟨.polynomial 29,[6, 178, 170],⟨areaIndex (1,3,4),true,(79159/250000)⟩⟩,
   .regular ⟨.polynomial 33,[25, 174, 16],⟨areaIndex (2,4,5),true,(40119/125000)⟩⟩, .regular ⟨.polynomial 30,[6, 168, 15, 169, 12],⟨areaIndex (2,3,8),true,(133399/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(133399/1000000)⟩, ⟨areaIndex (2,4,5),true,(40119/125000)⟩, ⟨areaIndex (1,3,4),true,(79159/250000)⟩,
   ⟨areaIndex (0,3,9),true,(313053/1000000)⟩, ⟨areaIndex (0,3,5),true,(79739/250000)⟩, ⟨areaIndex (0,2,8),true,(303837/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(336731/1000000)⟩, ⟨areaIndex (2,3,5),true,(717687/1000000)⟩, ⟨areaIndex (1,3,5),true,(704667/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(32659/250000)⟩, ⟨areaIndex (0,5,8),true,(33239/250000)⟩, ⟨areaIndex (3,4,7),false,(525103/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 6,[190, 23, 8, 176, 122],⟨areaIndex (1,5,7),true,(101239/1000000)⟩⟩, .regular ⟨.polynomial 34,[24, 178, 170, 2, 171, 28, 21],⟨areaIndex (5,7,8),true,(97049/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 178, 176, 192, 184, 9, 23],⟨areaIndex (1,3,7),true,(179441/1000000)⟩⟩, .regular ⟨.polynomial 12,[195, 21, 10, 185, 193, 177, 152],⟨areaIndex (2,4,7),true,(105147/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[186, 3, 22],⟨areaIndex (1,4,5),true,(317061/1000000)⟩⟩, .regular ⟨.polynomial 19,[5, 182, 178],⟨areaIndex (2,3,4),true,(319399/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 182, 24],⟨areaIndex (2,4,5),true,(320969/1000000)⟩⟩, .regular ⟨.polynomial 35,[177, 176, 5],⟨areaIndex (3,5,7),true,(283049/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[15],⟨areaIndex (3,4,5),false,(282313/1000000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (2,4,5),false,(680601/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (2,3,4),false,(679031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[171, 193, 88, 23, 16, 199, 188],⟨areaIndex (2,7,8),true,(117841/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(117841/1000000)⟩, ⟨areaIndex (2,3,4),false,(679031/1000000)⟩, ⟨areaIndex (2,4,5),false,(680601/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(282313/1000000)⟩, ⟨areaIndex (3,5,7),true,(283049/1000000)⟩, ⟨areaIndex (2,4,5),true,(320969/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(319399/1000000)⟩, ⟨areaIndex (1,4,5),true,(317061/1000000)⟩, ⟨areaIndex (2,4,7),true,(105147/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(179441/1000000)⟩, ⟨areaIndex (5,7,8),true,(97049/1000000)⟩, ⟨areaIndex (1,5,7),true,(101239/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[126, 26, 207, 24, 211, 7, 179],⟨areaIndex (4,5,7),true,(122863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[28, 1, 208, 219, 16, 191, 181],⟨areaIndex (3,7,9),true,(63539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[162, 1, 13, 196, 206, 8, 21],⟨areaIndex (2,3,7),true,(184869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[4, 188, 192, 15, 172, 171],⟨areaIndex (0,2,8),false,(380453/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[5, 189, 193, 16, 205, 13, 198],⟨areaIndex (1,7,8),true,(52419/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[139, 9, 193, 2, 139],⟨areaIndex (3,5,7),false,(629131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[8, 5, 194, 14, 231, 24, 229],⟨areaIndex (0,1,7),true,(3947/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 6, 195, 15, 8, 10],⟨areaIndex (3,4,7),false,(524957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 186, 189, 193, 24, 219, 217],⟨areaIndex (0,5,8),true,(133029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[3, 19, 190, 191, 29, 18],⟨areaIndex (1,3,8),true,(130691/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 191],⟨areaIndex (1,3,5),true,(44043/62500)⟩⟩, .regular ⟨.polynomial 24,[11, 192],⟨areaIndex (2,3,5),true,(717691/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(717691/1000000)⟩, ⟨areaIndex (1,3,5),true,(44043/62500)⟩, ⟨areaIndex (1,3,8),true,(130691/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(133029/1000000)⟩, ⟨areaIndex (3,4,7),false,(524957/1000000)⟩, ⟨areaIndex (0,1,7),true,(3947/31250)⟩,
   ⟨areaIndex (3,5,7),false,(629131/1000000)⟩, ⟨areaIndex (1,7,8),true,(52419/500000)⟩, ⟨areaIndex (0,2,8),false,(380453/500000)⟩,
   ⟨areaIndex (2,3,7),true,(184869/1000000)⟩, ⟨areaIndex (3,7,9),true,(63539/500000)⟩, ⟨areaIndex (4,5,7),true,(122863/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 32,[5, 101, 206],⟨areaIndex (0,1,4),true,(21047/62500)⟩⟩, .regular ⟨.polynomial 27,[225, 4, 195],⟨areaIndex (0,3,5),true,(319029/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[227, 220, 12],⟨areaIndex (0,3,9),true,(156539/500000)⟩⟩, .regular ⟨.polynomial 29,[5, 208, 200],⟨areaIndex (1,3,4),true,(316691/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[24, 204, 15],⟨areaIndex (2,4,5),true,(32101/100000)⟩⟩, .regular ⟨.polynomial 30,[5, 198, 14, 199, 11],⟨areaIndex (2,3,8),true,(133419/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[220, 22, 7, 206, 152],⟨areaIndex (1,5,7),true,(50639/500000)⟩⟩, .regular ⟨.polynomial 34,[23, 208, 200, 2, 201, 27, 20],⟨areaIndex (5,7,8),true,(24283/250000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 208, 206, 222, 214, 8, 22],⟨areaIndex (1,3,7),true,(35893/200000)⟩⟩, .regular ⟨.polynomial 12,[225, 20, 9, 215, 223, 207, 182],⟨areaIndex (2,4,7),true,(105151/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[216, 3, 21],⟨areaIndex (1,4,5),true,(317141/1000000)⟩⟩, .regular ⟨.polynomial 19,[5, 212, 208],⟨areaIndex (2,3,4),true,(319419/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(319419/1000000)⟩, ⟨areaIndex (1,4,5),true,(317141/1000000)⟩, ⟨areaIndex (2,4,7),true,(105151/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(35893/200000)⟩, ⟨areaIndex (5,7,8),true,(24283/250000)⟩, ⟨areaIndex (1,5,7),true,(50639/500000)⟩,
   ⟨areaIndex (2,3,8),true,(133419/1000000)⟩, ⟨areaIndex (2,4,5),true,(32101/100000)⟩, ⟨areaIndex (1,3,4),true,(316691/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(156539/500000)⟩, ⟨areaIndex (0,3,5),true,(319029/1000000)⟩, ⟨areaIndex (0,1,4),true,(21047/62500)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 20,[2, 212, 23],⟨areaIndex (2,4,5),true,(160507/500000)⟩⟩, .regular ⟨.polynomial 35,[207, 206, 5],⟨areaIndex (3,5,7),true,(70783/250000)⟩⟩,
   .regular ⟨.polynomial 21,[14],⟨areaIndex (3,4,5),false,(282309/1000000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (2,4,5),false,(680581/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (2,3,4),false,(339493/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[155, 24, 236, 22, 240, 6, 208],⟨areaIndex (4,5,7),true,(61437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[26, 30, 237, 248, 15, 220, 210],⟨areaIndex (3,7,9),true,(127083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[191, 1, 12, 225, 235, 7, 19],⟨areaIndex (2,3,7),true,(184881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[3, 217, 221, 14, 201, 200],⟨areaIndex (0,2,8),false,(380449/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[4, 218, 222, 15, 234, 12, 227],⟨areaIndex (1,7,8),true,(104843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[168, 8, 222, 2, 168],⟨areaIndex (3,5,7),false,(629119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[7, 5, 223, 13, 260, 22, 258],⟨areaIndex (0,1,7),true,(31577/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(31577/250000)⟩, ⟨areaIndex (3,5,7),false,(629119/1000000)⟩, ⟨areaIndex (1,7,8),true,(104843/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(380449/500000)⟩, ⟨areaIndex (2,3,7),true,(184881/1000000)⟩, ⟨areaIndex (3,7,9),true,(127083/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(61437/500000)⟩, ⟨areaIndex (2,3,4),false,(339493/500000)⟩, ⟨areaIndex (2,4,5),false,(680581/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(282309/1000000)⟩, ⟨areaIndex (3,5,7),true,(70783/250000)⟩, ⟨areaIndex (2,4,5),true,(160507/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[8, 6, 224, 14, 7, 9],⟨areaIndex (3,4,7),false,(524917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 215, 218, 222, 23, 248, 246],⟨areaIndex (0,5,8),true,(26609/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[3, 18, 219, 220, 27, 17],⟨areaIndex (1,3,8),true,(1307/10000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 19, 220, 221, 27, 7],⟨areaIndex (2,3,8),true,(133423/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[6, 221],⟨areaIndex (1,3,5),true,(704693/1000000)⟩⟩, .regular ⟨.polynomial 32,[5, 130, 235],⟨areaIndex (0,1,4),true,(84189/250000)⟩⟩,
   .regular ⟨.polynomial 27,[254, 4, 224],⟨areaIndex (0,3,5),true,(63809/200000)⟩⟩, .regular ⟨.polynomial 28,[256, 249, 12],⟨areaIndex (0,3,9),true,(313083/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[5, 237, 229],⟨areaIndex (1,3,4),true,(3167/10000)⟩⟩, .regular ⟨.polynomial 36,[5, 234, 230],⟨areaIndex (2,3,4),true,(319423/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[24, 234, 16],⟨areaIndex (2,4,5),true,(12841/40000)⟩⟩, .regular ⟨.polynomial 6,[249, 21, 6, 235, 181],⟨areaIndex (1,5,7),true,(101287/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(101287/1000000)⟩, ⟨areaIndex (2,4,5),true,(12841/40000)⟩, ⟨areaIndex (2,3,4),true,(319423/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(3167/10000)⟩, ⟨areaIndex (0,3,9),true,(313083/1000000)⟩, ⟨areaIndex (0,3,5),true,(63809/200000)⟩,
   ⟨areaIndex (0,1,4),true,(84189/250000)⟩, ⟨areaIndex (1,3,5),true,(704693/1000000)⟩, ⟨areaIndex (2,3,8),true,(133423/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(1307/10000)⟩, ⟨areaIndex (0,5,8),true,(26609/200000)⟩, ⟨areaIndex (3,4,7),false,(524917/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 34,[22, 237, 229, 1, 230, 26, 19],⟨areaIndex (5,7,8),true,(97153/1000000)⟩⟩, .regular ⟨.polynomial 11,[4, 237, 235, 251, 243, 37, 21],⟨areaIndex (1,3,7),true,(11217/62500)⟩⟩,
   .regular ⟨.polynomial 12,[254, 20, 38, 244, 252, 236, 211],⟨areaIndex (2,4,7),true,(1643/15625)⟩⟩, .regular ⟨.polynomial 17,[245, 3, 21],⟨areaIndex (1,4,5),true,(317161/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[1, 240, 22],⟨areaIndex (2,4,5),true,(160513/500000)⟩⟩, .regular ⟨.polynomial 35,[235, 234, 4],⟨areaIndex (3,5,7),true,(283153/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[8],⟨areaIndex (2,4,5),false,(680577/1000000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,4),false,(339487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[182, 22, 263, 20, 267, 4, 235],⟨areaIndex (4,5,7),true,(122877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[24, 57, 264, 275, 13, 247, 237],⟨areaIndex (3,7,9),true,(31771/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[218, 1, 10, 252, 262, 12, 46],⟨areaIndex (2,3,7),true,(46221/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[3, 244, 248, 19, 260, 9, 253],⟨areaIndex (1,7,8),true,(26211/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(26211/250000)⟩, ⟨areaIndex (2,3,7),true,(46221/250000)⟩, ⟨areaIndex (3,7,9),true,(31771/250000)⟩,
   ⟨areaIndex (4,5,7),true,(122877/1000000)⟩, ⟨areaIndex (2,3,4),false,(339487/500000)⟩, ⟨areaIndex (2,4,5),false,(680577/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(283153/1000000)⟩, ⟨areaIndex (2,4,5),true,(160513/500000)⟩, ⟨areaIndex (1,4,5),true,(317161/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(1643/15625)⟩, ⟨areaIndex (1,3,7),true,(11217/62500)⟩, ⟨areaIndex (5,7,8),true,(97153/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[194, 6, 248, 1, 262, 19],⟨areaIndex (1,5,7),true,(101289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[195, 7, 249, 2, 195],⟨areaIndex (3,5,7),false,(157279/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[7, 5, 250, 11, 6, 35],⟨areaIndex (3,4,7),false,(524907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 241, 244, 248, 20, 274, 272],⟨areaIndex (0,5,8),true,(133049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 15, 245, 246, 52, 5],⟨areaIndex (2,3,8),true,(8339/62500)⟩⟩, .regular ⟨.polynomial 23,[5, 246],⟨areaIndex (1,3,5),true,(352347/500000)⟩⟩,
   .regular ⟨.polynomial 27,[278, 2, 248],⟨areaIndex (0,3,5),true,(319049/1000000)⟩⟩, .regular ⟨.polynomial 28,[280, 273, 9],⟨areaIndex (0,3,9),true,(78271/250000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 257, 253],⟨areaIndex (2,3,4),true,(4991/15625)⟩⟩, .regular ⟨.polynomial 33,[18, 257, 12],⟨areaIndex (2,4,5),true,(321029/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[16, 259, 251, 0, 252, 19, 14],⟨areaIndex (5,7,8),true,(48579/500000)⟩⟩, .regular ⟨.polynomial 12,[275, 14, 59, 265, 273, 257, 232],⟨areaIndex (2,4,7),true,(105153/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(105153/1000000)⟩, ⟨areaIndex (5,7,8),true,(48579/500000)⟩, ⟨areaIndex (2,4,5),true,(321029/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(4991/15625)⟩, ⟨areaIndex (0,3,9),true,(78271/250000)⟩, ⟨areaIndex (0,3,5),true,(319049/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(352347/500000)⟩, ⟨areaIndex (2,3,8),true,(8339/62500)⟩, ⟨areaIndex (0,5,8),true,(133049/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(524907/1000000)⟩, ⟨areaIndex (3,5,7),false,(157279/250000)⟩, ⟨areaIndex (1,5,7),true,(101289/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 20,[0, 260, 15],⟨areaIndex (2,4,5),true,(32103/100000)⟩⟩, .regular ⟨.polynomial 35,[255, 254, 2],⟨areaIndex (3,5,7),true,(141579/500000)⟩⟩,
   .regular ⟨.polynomial 22,[5],⟨areaIndex (2,4,5),false,(10634/15625)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,4),false,(67897/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[236, 19, 15, 270, 280, 7, 64],⟨areaIndex (2,3,7),true,(36977/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[211, 3, 265, 0, 279, 11],⟨areaIndex (1,5,7),true,(10129/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[3, 21, 266, 6, 303, 36, 301],⟨areaIndex (0,1,7),true,(126309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[4, 22, 267, 7, 3, 52],⟨areaIndex (3,4,7),false,(524903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 258, 261, 265, 13, 291, 289],⟨areaIndex (0,5,8),true,(2661/20000)⟩⟩, .regular ⟨.polynomial 27,[293, 0, 263],⟨areaIndex (0,3,5),true,(6381/20000)⟩⟩,
   .regular ⟨.polynomial 37,[276, 4, 25],⟨areaIndex (1,4,5),true,(317167/1000000)⟩⟩, .regular ⟨.polynomial 34,[9, 272, 264, 10, 265, 11, 7],⟨areaIndex (5,7,8),true,(97159/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(97159/1000000)⟩, ⟨areaIndex (1,4,5),true,(317167/1000000)⟩, ⟨areaIndex (0,3,5),true,(6381/20000)⟩,
   ⟨areaIndex (0,5,8),true,(2661/20000)⟩, ⟨areaIndex (3,4,7),false,(524903/1000000)⟩, ⟨areaIndex (0,1,7),true,(126309/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(10129/100000)⟩, ⟨areaIndex (2,3,7),true,(36977/200000)⟩, ⟨areaIndex (2,3,4),false,(67897/100000)⟩,
   ⟨areaIndex (2,4,5),false,(10634/15625)⟩, ⟨areaIndex (3,5,7),true,(141579/500000)⟩, ⟨areaIndex (2,4,5),true,(32103/100000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 35,[266, 265, 0],⟨areaIndex (3,5,7),true,(283159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[211, 25, 292, 6, 296, 2, 264],⟨areaIndex (4,5,7),true,(61439/500000)⟩⟩,
   .regular ⟨.polynomial 33,[14, 274, 0],⟨areaIndex (2,4,5),true,(321031/1000000)⟩⟩, .regular ⟨.polynomial 34,[2, 276, 268, 0, 269, 15, 11],⟨areaIndex (5,7,8),true,(2429/25000)⟩⟩,
   .regular ⟨.polynomial 35,[270, 269, 0],⟨areaIndex (3,5,7),true,(7079/25000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(7079/25000)⟩, ⟨areaIndex (5,7,8),true,(2429/25000)⟩, ⟨areaIndex (2,4,5),true,(321031/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(61439/500000)⟩, ⟨areaIndex (3,5,7),true,(283159/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(6381/20000)⟩, ⟨areaIndex (0,3,9),true,(78271/250000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(105153/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(7079/25000)⟩]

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
  have hsub : exported.all (state20.contains) = true := by decide +kernel
  intro e he
  exact hb21 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmppStage0
