module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rppmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RppmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(838053/1000000)), ((105659/1000000),(28713/50000)), ((206633/500000),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(881867/1000000)), ((415943/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((198659/1000000),(907/1000)), ((119811/1000000),(333687/500000)), ((198659/1000000),(907/1000)), ((179717/500000),(907/1000)), ((148327/250000),(1)), ((119813/1000000),(748499/1000000))]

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
   Bracket.fact (0,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (3,5,8) true, Bracket.fact (4,8,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,7,9) false, Bracket.fact (3,5,7) true, Bracket.fact (0,3,8) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(480783131/500000000)⟩, ⟨areaIndex (2,3,4),false,(865733549/1000000000)⟩, ⟨areaIndex (1,4,9),false,(894341/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (1,2,8),false,(44001291/62500000)⟩,
   ⟨areaIndex (1,2,4),false,(48513/62500)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880189/1000000)⟩, ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,4),false,(881867/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(105659/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(30274035889/125000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩, ⟨areaIndex (0,1,3),true,(37775002747/250000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (480783131/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (865733549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (990173713/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (44001291/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (48513/62500) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (440094394341/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881867/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (30274035889/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (37775002747/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,3,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (1,3,4) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (1,4,9) 8

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨3,0,4,5,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 3 1 2 7 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 3 1 4 7 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 3 2 4 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 4 0 3 7 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 8 0 4 7 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 7 0 1 3 5

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 2 7 0 3 5 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 3 5 0 4 7 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 3 5 1 4 7 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 4 9 0 1 3 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 7 8 0 1 3 4

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 7 8 0 3 4 5

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,3,5,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,3,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (1,2,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (1,3,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (2,3,4,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,4,8,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,5,7,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (3,4,7,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (3,5,7,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .fan (0,2,4) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (1,2,4) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,2,8) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (1,8,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (2,3,4) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (2,4,5) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (2,4,9) 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (3,4,7) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨4,0,3,7,8⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 1 8 0 2 3 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 1 8 0 3 4 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 2 4 0 3 5 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 2 4 1 3 7 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 2 4 1 7 8 9

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (4,7,8,9)

def clause57 : Clause := [(relation57.index facts false).getD []]

def terms58 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms59 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation60 : Relation := .six 2 4 1 3 5 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 2 4 3 5 7 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (1,3,5) 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (1,7,8,9)

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (1,2,4,7)

def clause64 : Clause := [(relation64.index facts true).getD []]

def terms65 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause65 : Clause := [(terms65.index facts).getD []]

theorem clause65_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause65).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms65 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms65,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   clause58_holds S hs,
   clause59_holds S hs,
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   clause65_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 54, 51],⟨areaIndex (3,4,7),false,(6629/10000)⟩⟩, .regular ⟨.polynomial 1,[11, 51, 25],⟨areaIndex (0,3,8),false,(6629/10000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 56, 50],⟨areaIndex (3,5,7),false,(694189/1000000)⟩⟩, .regular ⟨.polynomial 3,[12, 56, 24],⟨areaIndex (0,5,8),false,(508189/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[8, 41, 28],⟨areaIndex (1,3,8),false,(708341/1000000)⟩⟩, .regular ⟨.polynomial 5,[7, 42, 19],⟨areaIndex (1,8,9),false,(708341/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[69, 42, 67, 49, 12],⟨areaIndex (0,1,9),true,(95809/1000000)⟩⟩, .regular ⟨.polynomial 7,[53, 46, 50, 49, 9],⟨areaIndex (1,2,3),true,(101179/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[50, 43, 48, 45, 3],⟨areaIndex (1,4,7),true,(103327/1000000)⟩⟩, .regular ⟨.polynomial 9,[66, 32, 65, 42, 10],⟨areaIndex (0,3,9),true,(12571/125000)⟩⟩,
   .regular ⟨.polynomial 10,[67, 32, 64, 44, 19],⟨areaIndex (2,3,7),true,(9381/62500)⟩⟩, .regular ⟨.polynomial 11,[68, 32, 64, 45, 20],⟨areaIndex (2,3,8),true,(61393/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(61393/250000)⟩, ⟨areaIndex (2,3,7),true,(9381/62500)⟩, ⟨areaIndex (0,3,9),true,(12571/125000)⟩,
   ⟨areaIndex (1,4,7),true,(103327/1000000)⟩, ⟨areaIndex (1,2,3),true,(101179/1000000)⟩, ⟨areaIndex (0,1,9),true,(95809/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(708341/1000000)⟩, ⟨areaIndex (1,3,8),false,(708341/1000000)⟩, ⟨areaIndex (0,5,8),false,(508189/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(694189/1000000)⟩, ⟨areaIndex (0,3,8),false,(6629/10000)⟩, ⟨areaIndex (3,4,7),false,(6629/10000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[68, 33, 65, 37, 21],⟨areaIndex (3,4,8),true,(51403/500000)⟩⟩, .regular ⟨.polynomial 13,[55, 29, 4, 0, 12],⟨areaIndex (1,4,8),true,(113387/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[74, 48, 69, 59, 17],⟨areaIndex (0,2,5),true,(26073/200000)⟩⟩, .regular ⟨.polynomial 15,[0, 36, 70, 42, 15],⟨areaIndex (0,5,8),true,(213973/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[42, 78, 51, 73, 60, 70, 14],⟨areaIndex (1,2,7),true,(94317/1000000)⟩⟩, .regular ⟨.polynomial 17,[33, 79, 52, 73, 3, 71, 15],⟨areaIndex (1,4,7),true,(33617/250000)⟩⟩,
   .regular ⟨.polynomial 18,[48, 8, 32, 75, 47, 71, 28],⟨areaIndex (2,8,9),true,(64623/500000)⟩⟩, .regular ⟨.polynomial 19,[73, 55, 38, 80, 9, 1, 23],⟨areaIndex (0,7,9),true,(3931/40000)⟩⟩,
   .regular ⟨.polynomial 20,[35, 78, 0, 6, 69, 55, 14],⟨areaIndex (0,4,7),true,(143479/1000000)⟩⟩, .regular ⟨.polynomial 21,[83, 49, 76, 4, 81, 10, 24],⟨areaIndex (0,2,7),true,(47197/500000)⟩⟩,
   .regular ⟨.polynomial 22,[77, 48, 43, 0, 75, 50, 18],⟨areaIndex (2,3,7),true,(24417/125000)⟩⟩, .regular ⟨.polynomial 23,[2, 44, 39, 78, 70, 48, 20],⟨areaIndex (0,4,8),true,(24931/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(24931/200000)⟩, ⟨areaIndex (2,3,7),true,(24417/125000)⟩, ⟨areaIndex (0,2,7),true,(47197/500000)⟩,
   ⟨areaIndex (0,4,7),true,(143479/1000000)⟩, ⟨areaIndex (0,7,9),true,(3931/40000)⟩, ⟨areaIndex (2,8,9),true,(64623/500000)⟩,
   ⟨areaIndex (1,4,7),true,(33617/250000)⟩, ⟨areaIndex (1,2,7),true,(94317/1000000)⟩, ⟨areaIndex (0,5,8),true,(213973/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(26073/200000)⟩, ⟨areaIndex (1,4,8),true,(113387/1000000)⟩, ⟨areaIndex (3,4,8),true,(51403/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[6, 45, 40, 65, 59, 49, 21],⟨areaIndex (1,4,8),true,(15431/125000)⟩⟩, .regular ⟨.polynomial 25,[87, 40, 79, 61, 84, 48, 33],⟨areaIndex (1,3,7),true,(131049/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[88, 42, 82, 61, 87, 46, 30],⟨areaIndex (0,7,8),true,(49433/500000)⟩⟩, .regular ⟨.polynomial 27,[52, 0, 79, 47, 82, 43, 37],⟨areaIndex (5,7,8),true,(97049/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[37, 12, 49],⟨areaIndex (0,3,8),false,(17913/31250)⟩⟩, .regular ⟨.polynomial 29,[83, 2, 49],⟨areaIndex (0,3,8),true,(142433/500000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 65, 56],⟨areaIndex (1,2,8),true,(280317/1000000)⟩⟩, .regular ⟨.polynomial 31,[5, 66, 51],⟨areaIndex (1,3,8),true,(317049/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[20, 62, 19],⟨areaIndex (2,3,4),true,(220689/500000)⟩⟩, .regular ⟨.polynomial 33,[63, 14, 47],⟨areaIndex (2,4,9),true,(157623/500000)⟩⟩,
   .regular ⟨.polynomial 34,[62, 60, 6],⟨areaIndex (2,5,8),true,(283049/1000000)⟩⟩, .regular ⟨.polynomial 35,[22, 55, 51],⟨areaIndex (3,4,7),true,(144403/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(144403/500000)⟩, ⟨areaIndex (2,5,8),true,(283049/1000000)⟩, ⟨areaIndex (2,4,9),true,(157623/500000)⟩,
   ⟨areaIndex (2,3,4),true,(220689/500000)⟩, ⟨areaIndex (1,3,8),true,(317049/1000000)⟩, ⟨areaIndex (1,2,8),true,(280317/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(142433/500000)⟩, ⟨areaIndex (0,3,8),false,(17913/31250)⟩, ⟨areaIndex (5,7,8),true,(97049/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(49433/500000)⟩, ⟨areaIndex (1,3,7),true,(131049/1000000)⟩, ⟨areaIndex (1,4,8),true,(15431/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[57, 56, 8],⟨areaIndex (3,5,7),true,(283049/1000000)⟩⟩, .regular ⟨.polynomial 37,[62],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 37,[72],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 38,[6],⟨areaIndex (2,4,5),false,(279311/500000)⟩⟩,
   .regular ⟨.polynomial 38,[72],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[51, 5, 20, 95, 34, 80, 77],⟨areaIndex (1,7,9),true,(159797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[51, 63, 26, 12, 51],⟨areaIndex (0,5,8),false,(502323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[52, 64, 27, 13, 100, 77],⟨areaIndex (2,3,8),true,(250197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[53, 65, 28, 14, 100, 69],⟨areaIndex (3,4,8),true,(51713/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[16, 65, 18, 99, 108, 37, 14],⟨areaIndex (1,2,7),true,(124801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[51, 72, 81, 0, 84, 78, 63],⟨areaIndex (4,5,7),true,(59621/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[51, 2, 22, 15, 51],⟨areaIndex (1,3,8),false,(667467/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(667467/1000000)⟩, ⟨areaIndex (4,5,7),true,(59621/500000)⟩, ⟨areaIndex (1,2,7),true,(124801/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(51713/500000)⟩, ⟨areaIndex (2,3,8),true,(250197/1000000)⟩, ⟨areaIndex (0,5,8),false,(502323/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(159797/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(279311/500000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,7),true,(283049/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[52, 3, 23, 16, 91, 81, 14],⟨areaIndex (2,8,9),true,(171787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[1, 69, 84, 23, 110, 105, 25],⟨areaIndex (0,4,7),true,(191363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[2, 70, 85, 24, 110, 105, 34],⟨areaIndex (0,5,7),true,(20049/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[10, 6, 81, 7, 58, 57],⟨areaIndex (1,2,8),false,(654259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 15, 80, 29, 115, 114, 112],⟨areaIndex (0,1,7),true,(98957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[15, 74, 18, 9, 116, 115, 113],⟨areaIndex (0,1,8),true,(111131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[16, 75, 19, 10, 111, 63],⟨areaIndex (0,3,8),false,(490423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[17, 76, 20, 11, 47, 58],⟨areaIndex (1,3,8),false,(284633/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[16, 9, 84, 87, 15, 17],⟨areaIndex (3,4,7),false,(265939/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[0, 73, 77, 12, 99, 39],⟨areaIndex (1,4,8),true,(29499/200000)⟩⟩,
   .regular ⟨.polynomial 39,[31, 74],⟨areaIndex (0,3,4),true,(174679/250000)⟩⟩, .regular ⟨.polynomial 40,[32, 31],⟨areaIndex (0,3,5),true,(140553/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(140553/200000)⟩, ⟨areaIndex (0,3,4),true,(174679/250000)⟩, ⟨areaIndex (1,4,8),true,(29499/200000)⟩,
   ⟨areaIndex (3,4,7),false,(265939/500000)⟩, ⟨areaIndex (1,3,8),false,(284633/500000)⟩, ⟨areaIndex (0,3,8),false,(490423/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(111131/1000000)⟩, ⟨areaIndex (0,1,7),true,(98957/1000000)⟩, ⟨areaIndex (1,2,8),false,(654259/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(20049/100000)⟩, ⟨areaIndex (0,4,7),true,(191363/1000000)⟩, ⟨areaIndex (2,8,9),true,(171787/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[95, 32],⟨areaIndex (1,3,5),true,(696899/1000000)⟩⟩, .regular ⟨.polynomial 42,[39, 11, 92],⟨areaIndex (0,2,4),true,(378757/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[71, 116, 11],⟨areaIndex (3,5,7),false,(586699/1000000)⟩⟩, .regular ⟨.polynomial 43,[17, 45, 94],⟨areaIndex (1,2,4),true,(352269/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[18, 99, 90],⟨areaIndex (1,2,8),true,(310801/1000000)⟩⟩, .regular ⟨.polynomial 45,[100, 23, 78],⟨areaIndex (1,8,9),true,(345797/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[22, 96, 21],⟨areaIndex (2,3,4),true,(446623/1000000)⟩⟩, .regular ⟨.polynomial 47,[98, 95, 20],⟨areaIndex (2,4,5),true,(152621/500000)⟩⟩,
   .regular ⟨.polynomial 48,[98, 19, 82],⟨areaIndex (2,4,9),true,(357787/1000000)⟩⟩, .regular ⟨.polynomial 49,[24, 89, 85],⟨areaIndex (3,4,7),true,(144713/500000)⟩⟩,
   .regular ⟨.polynomial 7,[6, 109, 113, 112, 72],⟨areaIndex (1,2,3),true,(54399/500000)⟩⟩, .regular ⟨.polynomial 8,[113, 106, 45, 13, 15],⟨areaIndex (1,4,7),true,(147331/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(147331/1000000)⟩, ⟨areaIndex (1,2,3),true,(54399/500000)⟩, ⟨areaIndex (3,4,7),true,(144713/500000)⟩,
   ⟨areaIndex (2,4,9),true,(357787/1000000)⟩, ⟨areaIndex (2,4,5),true,(152621/500000)⟩, ⟨areaIndex (2,3,4),true,(446623/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(345797/1000000)⟩, ⟨areaIndex (1,2,8),true,(310801/1000000)⟩, ⟨areaIndex (1,2,4),true,(352269/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(586699/1000000)⟩, ⟨areaIndex (0,2,4),true,(378757/1000000)⟩, ⟨areaIndex (1,3,5),true,(696899/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 12,[13, 93, 42, 97, 81],⟨areaIndex (3,4,8),true,(25981/250000)⟩⟩, .regular ⟨.polynomial 50,[2, 96, 115, 106, 32],⟨areaIndex (1,3,9),true,(2071/20000)⟩⟩,
   .regular ⟨.polynomial 51,[15, 90, 24, 1, 17],⟨areaIndex (0,4,8),true,(79781/500000)⟩⟩, .regular ⟨.polynomial 13,[117, 91, 3, 2, 18],⟨areaIndex (1,4,8),true,(75067/500000)⟩⟩,
   .regular ⟨.polynomial 16,[102, 138, 111, 133, 11, 130, 21],⟨areaIndex (1,2,7),true,(66759/500000)⟩⟩, .regular ⟨.polynomial 17,[93, 139, 112, 18, 1, 131, 22],⟨areaIndex (1,4,7),true,(94811/500000)⟩⟩,
   .regular ⟨.polynomial 52,[135, 113, 55, 24, 132, 13, 22],⟨areaIndex (0,2,7),true,(64237/500000)⟩⟩, .regular ⟨.polynomial 53,[20, 114, 9, 25, 133, 3, 23],⟨areaIndex (0,4,7),true,(24397/125000)⟩⟩,
   .regular ⟨.polynomial 54,[20, 110, 101, 18, 50, 12, 39],⟨areaIndex (0,5,8),true,(260103/1000000)⟩⟩, .regular ⟨.polynomial 55,[55, 111, 116, 14, 49, 112, 87],⟨areaIndex (3,7,8),true,(107199/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[117, 13, 16, 113, 40, 112, 88],⟨areaIndex (7,8,9),true,(25861/250000)⟩⟩, .regular ⟨.polynomial 22,[23, 109, 104, 4, 53, 111, 40],⟨areaIndex (2,3,7),true,(41327/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(41327/200000)⟩, ⟨areaIndex (7,8,9),true,(25861/250000)⟩, ⟨areaIndex (3,7,8),true,(107199/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(260103/1000000)⟩, ⟨areaIndex (0,4,7),true,(24397/125000)⟩, ⟨areaIndex (0,2,7),true,(64237/500000)⟩,
   ⟨areaIndex (1,4,7),true,(94811/500000)⟩, ⟨areaIndex (1,2,7),true,(66759/500000)⟩, ⟨areaIndex (1,4,8),true,(75067/500000)⟩,
   ⟨areaIndex (0,4,8),true,(79781/500000)⟩, ⟨areaIndex (1,3,9),true,(2071/20000)⟩, ⟨areaIndex (3,4,8),true,(25981/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 24,[6, 105, 100, 23, 119, 109, 21],⟨areaIndex (1,4,8),true,(155267/1000000)⟩⟩, .regular ⟨.polynomial 25,[147, 100, 139, 121, 32, 108, 93],⟨areaIndex (1,3,7),true,(65839/500000)⟩⟩,
   .regular ⟨.polynomial 26,[148, 102, 27, 121, 147, 4, 90],⟨areaIndex (0,7,8),true,(50517/500000)⟩⟩, .regular ⟨.polynomial 27,[112, 0, 139, 5, 27, 103, 97],⟨areaIndex (5,7,8),true,(99803/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[142, 1, 6],⟨areaIndex (0,3,8),true,(301233/1000000)⟩⟩, .regular ⟨.polynomial 30,[12, 124, 115],⟨areaIndex (1,2,8),true,(159759/500000)⟩⟩,
   .regular ⟨.polynomial 31,[4, 125, 8],⟨areaIndex (1,3,8),true,(331877/1000000)⟩⟩, .regular ⟨.polynomial 32,[47, 121, 18],⟨areaIndex (2,3,4),true,(447121/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[120, 118, 4],⟨areaIndex (2,5,8),true,(285803/1000000)⟩⟩, .regular ⟨.polynomial 35,[20, 11, 109],⟨areaIndex (3,4,7),true,(304123/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[115, 12, 6],⟨areaIndex (3,5,7),true,(150001/500000)⟩⟩, .regular ⟨.polynomial 57,[111, 109, 12],⟨areaIndex (4,7,9),true,(72361/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(72361/250000)⟩, ⟨areaIndex (3,5,7),true,(150001/500000)⟩, ⟨areaIndex (3,4,7),true,(304123/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(285803/1000000)⟩, ⟨areaIndex (2,3,4),true,(447121/1000000)⟩, ⟨areaIndex (1,3,8),true,(331877/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(159759/500000)⟩, ⟨areaIndex (0,3,8),true,(301233/1000000)⟩, ⟨areaIndex (5,7,8),true,(99803/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(50517/500000)⟩, ⟨areaIndex (1,3,7),true,(65839/500000)⟩, ⟨areaIndex (1,4,8),true,(155267/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.support 58 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [6, 40] ⟨areaIndex (1,2,3),true,(35429/250000)⟩, .regular ⟨.polynomial 38,[5],⟨areaIndex (2,4,5),false,(552879/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[30],⟨areaIndex (2,3,4),false,(347379/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[109, 5, 19, 153, 92, 25, 135],⟨areaIndex (1,7,9),true,(81561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[109, 121, 19, 11, 109],⟨areaIndex (0,5,8),false,(121489/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[110, 122, 20, 12, 158, 135],⟨areaIndex (2,3,8),true,(131551/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[111, 123, 21, 13, 43, 127],⟨areaIndex (3,4,8),true,(105653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[48, 21, 16, 157, 166, 6, 13],⟨areaIndex (1,2,7),true,(145991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[52, 130, 139, 0, 142, 36, 121],⟨areaIndex (4,5,7),true,(15621/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[109, 2, 20, 14, 148, 138, 36],⟨areaIndex (2,8,9),true,(95629/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[50, 24, 141, 20, 167, 47, 31],⟨areaIndex (0,4,7),true,(107507/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[8, 4, 137, 5, 114, 113],⟨areaIndex (1,2,8),false,(129433/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(129433/200000)⟩, ⟨areaIndex (0,4,7),true,(107507/500000)⟩, ⟨areaIndex (2,8,9),true,(95629/500000)⟩,
   ⟨areaIndex (4,5,7),true,(15621/125000)⟩, ⟨areaIndex (1,2,7),true,(145991/1000000)⟩, ⟨areaIndex (3,4,8),true,(105653/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(131551/500000)⟩, ⟨areaIndex (0,5,8),false,(121489/250000)⟩, ⟨areaIndex (1,7,9),true,(81561/500000)⟩,
   ⟨areaIndex (2,3,4),false,(347379/500000)⟩, ⟨areaIndex (2,4,5),false,(552879/1000000)⟩, ⟨areaIndex (1,2,3),true,(35429/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[70, 129, 15, 6, 165, 117],⟨areaIndex (0,3,8),false,(487751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[71, 130, 16, 7, 12, 112],⟨areaIndex (1,3,8),false,(562103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 5, 138, 141, 11, 71],⟨areaIndex (3,4,7),false,(41/80)⟩⟩, .regular ⟨.polynomial 39,[24, 127],⟨areaIndex (0,3,4),true,(175221/250000)⟩⟩,
   .regular ⟨.polynomial 40,[25, 24],⟨areaIndex (0,3,5),true,(707687/1000000)⟩⟩, .regular ⟨.polynomial 41,[148, 25],⟨areaIndex (1,3,5),true,(699653/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[140, 32],⟨areaIndex (2,3,5),true,(707049/1000000)⟩⟩, .regular ⟨.polynomial 42,[36, 8, 146],⟨areaIndex (0,2,4),true,(54561/125000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 38, 147],⟨areaIndex (1,2,4),true,(428613/1000000)⟩⟩, .regular ⟨.polynomial 44,[13, 152, 143],⟨areaIndex (1,2,8),true,(331991/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[153, 18, 35],⟨areaIndex (1,8,9),true,(179783/500000)⟩⟩, .regular ⟨.polynomial 46,[17, 149, 16],⟨areaIndex (2,3,4),true,(92351/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(92351/200000)⟩, ⟨areaIndex (1,8,9),true,(179783/500000)⟩, ⟨areaIndex (1,2,8),true,(331991/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(428613/1000000)⟩, ⟨areaIndex (0,2,4),true,(54561/125000)⟩, ⟨areaIndex (2,3,5),true,(707049/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(699653/1000000)⟩, ⟨areaIndex (0,3,5),true,(707687/1000000)⟩, ⟨areaIndex (0,3,4),true,(175221/250000)⟩,
   ⟨areaIndex (3,4,7),false,(41/80)⟩, ⟨areaIndex (1,3,8),false,(562103/1000000)⟩, ⟨areaIndex (0,3,8),false,(487751/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 47,[151, 148, 15],⟨areaIndex (2,4,5),true,(38871/125000)⟩⟩, .regular ⟨.polynomial 48,[151, 15, 135],⟨areaIndex (2,4,9),true,(188629/500000)⟩⟩,
   .regular ⟨.polynomial 11,[179, 143, 33, 7, 131],⟨areaIndex (2,3,8),true,(267567/1000000)⟩⟩, .regular ⟨.polynomial 12,[11, 144, 34, 148, 132],⟨areaIndex (3,4,8),true,(52941/500000)⟩⟩,
   .regular ⟨.polynomial 50,[27, 147, 166, 157, 25],⟨areaIndex (1,3,9),true,(27967/250000)⟩⟩, .regular ⟨.polynomial 51,[13, 141, 18, 1, 14],⟨areaIndex (0,4,8),true,(85803/500000)⟩⟩,
   .regular ⟨.polynomial 13,[168, 142, 48, 2, 15],⟨areaIndex (1,4,8),true,(165111/1000000)⟩⟩, .regular ⟨.polynomial 17,[143, 189, 162, 15, 0, 181, 18],⟨areaIndex (1,4,7),true,(19393/100000)⟩⟩,
   .regular ⟨.polynomial 54,[15, 158, 149, 12, 39, 7, 29],⟨areaIndex (0,5,8),true,(71997/250000)⟩⟩, .regular ⟨.polynomial 60,[15, 159, 150, 12, 38, 8, 30],⟨areaIndex (1,5,8),true,(149787/500000)⟩⟩,
   .regular ⟨.polynomial 55,[44, 160, 165, 10, 39, 161, 136],⟨areaIndex (3,7,8),true,(6929/62500)⟩⟩, .regular ⟨.polynomial 56,[166, 9, 12, 162, 31, 161, 137],⟨areaIndex (7,8,9),true,(4313/40000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(4313/40000)⟩, ⟨areaIndex (3,7,8),true,(6929/62500)⟩, ⟨areaIndex (1,5,8),true,(149787/500000)⟩,
   ⟨areaIndex (0,5,8),true,(71997/250000)⟩, ⟨areaIndex (1,4,7),true,(19393/100000)⟩, ⟨areaIndex (1,4,8),true,(165111/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(85803/500000)⟩, ⟨areaIndex (1,3,9),true,(27967/250000)⟩, ⟨areaIndex (3,4,8),true,(52941/500000)⟩,
   ⟨areaIndex (2,3,8),true,(267567/1000000)⟩, ⟨areaIndex (2,4,9),true,(188629/500000)⟩, ⟨areaIndex (2,4,5),true,(38871/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 61,[37, 162, 1, 11, 153, 163, 33],⟨areaIndex (5,7,8),true,(25557/250000)⟩⟩, .regular ⟨.polynomial 21,[195, 161, 20, 29, 193, 49, 136],⟨areaIndex (0,2,7),true,(6897/50000)⟩⟩,
   .regular ⟨.polynomial 22,[21, 160, 155, 0, 45, 162, 33],⟨areaIndex (2,3,7),true,(5487/25000)⟩⟩, .regular ⟨.polynomial 25,[197, 39, 189, 171, 82, 158, 143],⟨areaIndex (1,3,7),true,(133471/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[198, 152, 24, 171, 197, 5, 140],⟨areaIndex (0,7,8),true,(101693/1000000)⟩⟩, .regular ⟨.polynomial 29,[191, 0, 6],⟨areaIndex (0,3,8),true,(305557/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 173, 7],⟨areaIndex (1,3,8),true,(67467/200000)⟩⟩, .regular ⟨.polynomial 32,[16, 169, 15],⟨areaIndex (2,3,4),true,(466449/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[168, 166, 7],⟨areaIndex (2,5,8),true,(72057/250000)⟩⟩, .regular ⟨.polynomial 35,[17, 10, 157],⟨areaIndex (3,4,7),true,(154873/500000)⟩⟩,
   .regular ⟨.polynomial 36,[163, 11, 9],⟨areaIndex (3,5,7),true,(76523/250000)⟩⟩, .regular ⟨.polynomial 57,[159, 157, 11],⟨areaIndex (4,7,9),true,(11753/40000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(11753/40000)⟩, ⟨areaIndex (3,5,7),true,(76523/250000)⟩, ⟨areaIndex (3,4,7),true,(154873/500000)⟩,
   ⟨areaIndex (2,5,8),true,(72057/250000)⟩, ⟨areaIndex (2,3,4),true,(466449/1000000)⟩, ⟨areaIndex (1,3,8),true,(67467/200000)⟩,
   ⟨areaIndex (0,3,8),true,(305557/1000000)⟩, ⟨areaIndex (0,7,8),true,(101693/1000000)⟩, ⟨areaIndex (1,3,7),true,(133471/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(5487/25000)⟩, ⟨areaIndex (0,2,7),true,(6897/50000)⟩, ⟨areaIndex (5,7,8),true,(25557/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.support 58 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [26, 34] ⟨areaIndex (1,2,3),true,(149573/1000000)⟩, .regular ⟨.polynomial 37,[30],⟨areaIndex (3,4,5),false,(292951/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[6],⟨areaIndex (2,4,5),false,(533551/1000000)⟩⟩, .regular ⟨.polynomial 38,[26],⟨areaIndex (2,3,4),false,(86129/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[158, 6, 41, 202, 141, 23, 184],⟨areaIndex (1,7,9),true,(16541/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[158, 170, 20, 11, 158],⟨areaIndex (0,5,8),false,(15051/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[159, 171, 21, 12, 207, 35],⟨areaIndex (2,3,8),true,(271041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[160, 172, 22, 13, 39, 176],⟨areaIndex (3,4,8),true,(106339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[43, 21, 15, 206, 215, 7, 34],⟨areaIndex (1,2,7),true,(150363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[45, 179, 188, 0, 191, 32, 170],⟨areaIndex (4,5,7),true,(126141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[158, 2, 27, 15, 197, 187, 32],⟨areaIndex (2,8,9),true,(100109/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[45, 24, 190, 19, 216, 43, 29],⟨areaIndex (0,4,7),true,(109899/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(109899/500000)⟩, ⟨areaIndex (2,8,9),true,(100109/500000)⟩, ⟨areaIndex (4,5,7),true,(126141/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(150363/1000000)⟩, ⟨areaIndex (3,4,8),true,(106339/1000000)⟩, ⟨areaIndex (2,3,8),true,(271041/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(15051/31250)⟩, ⟨areaIndex (1,7,9),true,(16541/100000)⟩, ⟨areaIndex (2,3,4),false,(86129/125000)⟩,
   ⟨areaIndex (2,4,5),false,(533551/1000000)⟩, ⟨areaIndex (3,4,5),false,(292951/1000000)⟩, ⟨areaIndex (1,2,3),true,(149573/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[46, 25, 191, 20, 216, 43, 27],⟨areaIndex (0,5,7),true,(240999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[9, 5, 187, 6, 164, 163],⟨areaIndex (1,2,8),false,(16133/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[120, 179, 17, 7, 215, 167],⟨areaIndex (0,3,8),false,(485397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[121, 180, 18, 8, 14, 162],⟨areaIndex (1,3,8),false,(11173/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 6, 188, 191, 12, 14],⟨areaIndex (3,4,7),false,(499893/1000000)⟩⟩, .regular ⟨.polynomial 39,[24, 177],⟨areaIndex (0,3,4),true,(701543/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[25, 29],⟨areaIndex (0,3,5),true,(710771/1000000)⟩⟩, .regular ⟨.polynomial 59,[189, 32],⟨areaIndex (2,3,5),true,(355357/500000)⟩⟩,
   .regular ⟨.polynomial 42,[30, 8, 195],⟨areaIndex (0,2,4),true,(225369/500000)⟩⟩, .regular ⟨.polynomial 2,[174, 219, 8],⟨areaIndex (3,5,7),false,(54619/100000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 38, 197],⟨areaIndex (1,2,4),true,(437293/1000000)⟩⟩, .regular ⟨.polynomial 44,[14, 202, 193],⟨areaIndex (1,2,8),true,(336363/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(336363/1000000)⟩, ⟨areaIndex (1,2,4),true,(437293/1000000)⟩, ⟨areaIndex (3,5,7),false,(54619/100000)⟩,
   ⟨areaIndex (0,2,4),true,(225369/500000)⟩, ⟨areaIndex (2,3,5),true,(355357/500000)⟩, ⟨areaIndex (0,3,5),true,(710771/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(701543/1000000)⟩, ⟨areaIndex (3,4,7),false,(499893/1000000)⟩, ⟨areaIndex (1,3,8),false,(11173/20000)⟩,
   ⟨areaIndex (0,3,8),false,(485397/1000000)⟩, ⟨areaIndex (1,2,8),false,(16133/25000)⟩, ⟨areaIndex (0,5,7),true,(240999/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 62,[29, 38, 189],⟨areaIndex (1,3,5),true,(729909/1000000)⟩⟩, .regular ⟨.polynomial 45,[204, 20, 37],⟨areaIndex (1,8,9),true,(73247/200000)⟩⟩,
   .regular ⟨.polynomial 46,[19, 200, 18],⟨areaIndex (2,3,4),true,(23519/50000)⟩⟩, .regular ⟨.polynomial 47,[202, 199, 17],⟨areaIndex (2,4,5),true,(312141/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[202, 17, 186],⟨areaIndex (2,4,9),true,(193109/500000)⟩⟩, .regular ⟨.polynomial 11,[230, 194, 35, 9, 182],⟨areaIndex (2,3,8),true,(272313/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[12, 195, 36, 199, 183],⟨areaIndex (3,4,8),true,(106409/1000000)⟩⟩, .regular ⟨.polynomial 50,[30, 198, 217, 208, 27],⟨areaIndex (1,3,9),true,(56929/500000)⟩⟩,
   .regular ⟨.polynomial 51,[14, 192, 20, 1, 15],⟨areaIndex (0,4,8),true,(177301/1000000)⟩⟩, .regular ⟨.polynomial 13,[219, 193, 49, 2, 16],⟨areaIndex (1,4,8),true,(21299/125000)⟩⟩,
   .regular ⟨.polynomial 17,[194, 240, 213, 16, 0, 232, 19],⟨areaIndex (1,4,7),true,(196009/1000000)⟩⟩, .regular ⟨.polynomial 54,[16, 209, 200, 14, 41, 7, 31],⟨areaIndex (0,5,8),true,(36899/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(36899/125000)⟩, ⟨areaIndex (1,4,7),true,(196009/1000000)⟩, ⟨areaIndex (1,4,8),true,(21299/125000)⟩,
   ⟨areaIndex (0,4,8),true,(177301/1000000)⟩, ⟨areaIndex (1,3,9),true,(56929/500000)⟩, ⟨areaIndex (3,4,8),true,(106409/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(272313/1000000)⟩, ⟨areaIndex (2,4,9),true,(193109/500000)⟩, ⟨areaIndex (2,4,5),true,(312141/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(23519/50000)⟩, ⟨areaIndex (1,8,9),true,(73247/200000)⟩, ⟨areaIndex (1,3,5),true,(729909/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 60,[11, 210, 201, 13, 41, 8, 32],⟨areaIndex (1,5,8),true,(77589/250000)⟩⟩, .regular ⟨.polynomial 55,[45, 211, 216, 10, 42, 212, 187],⟨areaIndex (3,7,8),true,(56383/500000)⟩⟩,
   .regular ⟨.polynomial 56,[217, 9, 12, 213, 33, 212, 188],⟨areaIndex (7,8,9),true,(27493/250000)⟩⟩, .regular ⟨.polynomial 61,[40, 213, 1, 11, 204, 214, 35],⟨areaIndex (5,7,8),true,(2099/20000)⟩⟩,
   .regular ⟨.polynomial 21,[246, 212, 21, 31, 244, 49, 187],⟨areaIndex (0,2,7),true,(7137/50000)⟩⟩, .regular ⟨.polynomial 22,[22, 211, 206, 0, 47, 213, 35],⟨areaIndex (2,3,7),true,(3497/15625)⟩⟩,
   .regular ⟨.polynomial 24,[7, 207, 202, 17, 221, 211, 20],⟨areaIndex (1,4,8),true,(173491/1000000)⟩⟩, .regular ⟨.polynomial 25,[249, 43, 241, 223, 134, 210, 195],⟨areaIndex (1,3,7),true,(134223/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[250, 204, 26, 223, 249, 6, 192],⟨areaIndex (0,7,8),true,(50993/500000)⟩⟩, .regular ⟨.polynomial 29,[243, 0, 7],⟨areaIndex (0,3,8),true,(38469/125000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 225, 8],⟨areaIndex (1,3,8),true,(339989/1000000)⟩⟩, .regular ⟨.polynomial 32,[17, 221, 16],⟨areaIndex (2,3,4),true,(235861/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(235861/500000)⟩, ⟨areaIndex (1,3,8),true,(339989/1000000)⟩, ⟨areaIndex (0,3,8),true,(38469/125000)⟩,
   ⟨areaIndex (0,7,8),true,(50993/500000)⟩, ⟨areaIndex (1,3,7),true,(134223/1000000)⟩, ⟨areaIndex (1,4,8),true,(173491/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(3497/15625)⟩, ⟨areaIndex (0,2,7),true,(7137/50000)⟩, ⟨areaIndex (5,7,8),true,(2099/20000)⟩,
   ⟨areaIndex (7,8,9),true,(27493/250000)⟩, ⟨areaIndex (3,7,8),true,(56383/500000)⟩, ⟨areaIndex (1,5,8),true,(77589/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 34,[220, 218, 8],⟨areaIndex (2,5,8),true,(5819/20000)⟩⟩, .regular ⟨.polynomial 35,[18, 11, 209],⟨areaIndex (3,4,7),true,(12487/40000)⟩⟩,
   .regular ⟨.polynomial 36,[215, 12, 10],⟨areaIndex (3,5,7),true,(77679/250000)⟩⟩, .regular ⟨.polynomial 57,[211, 209, 12],⟨areaIndex (4,7,9),true,(73993/250000)⟩⟩,
   .support 58 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [28, 36] ⟨areaIndex (1,2,3),true,(76339/500000)⟩, .regular ⟨.polynomial 37,[33],⟨areaIndex (3,4,5),false,(144643/500000)⟩⟩,
   .regular ⟨.polynomial 38,[6],⟨areaIndex (2,4,5),false,(264139/500000)⟩⟩, .regular ⟨.polynomial 38,[27],⟨areaIndex (2,3,4),false,(687859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[210, 6, 44, 254, 193, 24, 236],⟨areaIndex (1,7,9),true,(2594/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[210, 222, 21, 11, 210],⟨areaIndex (0,5,8),false,(479437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[211, 223, 22, 12, 259, 38],⟨areaIndex (2,3,8),true,(137043/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[212, 224, 23, 13, 41, 228],⟨areaIndex (3,4,8),true,(106641/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(106641/1000000)⟩, ⟨areaIndex (2,3,8),true,(137043/500000)⟩, ⟨areaIndex (0,5,8),false,(479437/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(2594/15625)⟩, ⟨areaIndex (2,3,4),false,(687859/1000000)⟩, ⟨areaIndex (2,4,5),false,(264139/500000)⟩,
   ⟨areaIndex (3,4,5),false,(144643/500000)⟩, ⟨areaIndex (1,2,3),true,(76339/500000)⟩, ⟨areaIndex (4,7,9),true,(73993/250000)⟩,
   ⟨areaIndex (3,5,7),true,(77679/250000)⟩, ⟨areaIndex (3,4,7),true,(12487/40000)⟩, ⟨areaIndex (2,5,8),true,(5819/20000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[45, 22, 15, 258, 267, 7, 36],⟨areaIndex (1,2,7),true,(76083/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[47, 231, 240, 0, 243, 33, 222],⟨areaIndex (4,5,7),true,(25281/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[210, 2, 19, 15, 249, 239, 33],⟨areaIndex (2,8,9),true,(51117/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[47, 25, 242, 19, 268, 45, 30],⟨areaIndex (0,4,7),true,(22207/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[48, 26, 243, 20, 268, 45, 28],⟨areaIndex (0,5,7),true,(244421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[9, 5, 239, 6, 216, 215],⟨areaIndex (1,2,8),false,(161189/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[172, 231, 17, 7, 267, 219],⟨areaIndex (0,3,8),false,(120689/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[173, 232, 18, 8, 14, 214],⟨areaIndex (1,3,8),false,(3471/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 6, 240, 243, 12, 14],⟨areaIndex (3,4,7),false,(2483/5000)⟩⟩, .regular ⟨.polynomial 39,[24, 229],⟨areaIndex (0,3,4),true,(175459/250000)⟩⟩,
   .regular ⟨.polynomial 40,[25, 30],⟨areaIndex (0,3,5),true,(356893/500000)⟩⟩, .regular ⟨.polynomial 59,[241, 33],⟨areaIndex (2,3,5),true,(89077/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(89077/125000)⟩, ⟨areaIndex (0,3,5),true,(356893/500000)⟩, ⟨areaIndex (0,3,4),true,(175459/250000)⟩,
   ⟨areaIndex (3,4,7),false,(2483/5000)⟩, ⟨areaIndex (1,3,8),false,(3471/6250)⟩, ⟨areaIndex (0,3,8),false,(120689/250000)⟩,
   ⟨areaIndex (1,2,8),false,(161189/250000)⟩, ⟨areaIndex (0,5,7),true,(244421/1000000)⟩, ⟨areaIndex (0,4,7),true,(22207/100000)⟩,
   ⟨areaIndex (2,8,9),true,(51117/250000)⟩, ⟨areaIndex (4,5,7),true,(25281/200000)⟩, ⟨areaIndex (1,2,7),true,(76083/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 42,[31, 8, 247],⟨areaIndex (0,2,4),true,(45781/100000)⟩⟩, .regular ⟨.polynomial 2,[226, 271, 8],⟨areaIndex (3,5,7),false,(33923/62500)⟩⟩,
   .regular ⟨.polynomial 43,[13, 39, 249],⟨areaIndex (1,2,4),true,(17647/40000)⟩⟩, .regular ⟨.polynomial 44,[14, 254, 245],⟨areaIndex (1,2,8),true,(169083/500000)⟩⟩,
   .regular ⟨.polynomial 62,[29, 39, 241],⟨areaIndex (1,3,5),true,(148669/200000)⟩⟩, .regular ⟨.polynomial 45,[256, 20, 38],⟨areaIndex (1,8,9),true,(92247/250000)⟩⟩,
   .regular ⟨.polynomial 46,[19, 252, 18],⟨areaIndex (2,3,4),true,(473727/1000000)⟩⟩, .regular ⟨.polynomial 47,[254, 251, 17],⟨areaIndex (2,4,5),true,(62481/200000)⟩⟩,
   .regular ⟨.polynomial 48,[254, 17, 238],⟨areaIndex (2,4,9),true,(97617/250000)⟩⟩, .regular ⟨.polynomial 11,[282, 246, 35, 9, 234],⟨areaIndex (2,3,8),true,(274751/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[12, 247, 36, 251, 235],⟨areaIndex (3,4,8),true,(6667/62500)⟩⟩, .regular ⟨.polynomial 50,[30, 250, 269, 260, 27],⟨areaIndex (1,3,9),true,(14309/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(14309/125000)⟩, ⟨areaIndex (3,4,8),true,(6667/62500)⟩, ⟨areaIndex (2,3,8),true,(274751/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(97617/250000)⟩, ⟨areaIndex (2,4,5),true,(62481/200000)⟩, ⟨areaIndex (2,3,4),true,(473727/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(92247/250000)⟩, ⟨areaIndex (1,3,5),true,(148669/200000)⟩, ⟨areaIndex (1,2,8),true,(169083/500000)⟩,
   ⟨areaIndex (1,2,4),true,(17647/40000)⟩, ⟨areaIndex (3,5,7),false,(33923/62500)⟩, ⟨areaIndex (0,2,4),true,(45781/100000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 51,[14, 244, 20, 1, 15],⟨areaIndex (0,4,8),true,(2799/15625)⟩⟩, .regular ⟨.polynomial 17,[245, 291, 264, 15, 42, 283, 18],⟨areaIndex (1,4,7),true,(98867/500000)⟩⟩,
   .regular ⟨.polynomial 54,[15, 260, 251, 13, 40, 6, 30],⟨areaIndex (0,5,8),true,(149087/500000)⟩⟩, .regular ⟨.polynomial 60,[10, 261, 252, 12, 40, 7, 31],⟨areaIndex (1,5,8),true,(157281/500000)⟩⟩,
   .regular ⟨.polynomial 55,[44, 262, 267, 9, 41, 263, 238],⟨areaIndex (3,7,8),true,(4543/40000)⟩⟩, .regular ⟨.polynomial 56,[268, 8, 11, 264, 32, 263, 239],⟨areaIndex (7,8,9),true,(110883/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[39, 264, 1, 10, 255, 265, 34],⟨areaIndex (5,7,8),true,(21233/200000)⟩⟩, .regular ⟨.polynomial 21,[297, 263, 20, 30, 295, 49, 238],⟨areaIndex (0,2,7),true,(18113/125000)⟩⟩,
   .regular ⟨.polynomial 22,[21, 262, 257, 0, 46, 264, 34],⟨areaIndex (2,3,7),true,(226263/1000000)⟩⟩, .regular ⟨.polynomial 24,[7, 258, 253, 16, 272, 262, 19],⟨areaIndex (1,4,8),true,(177183/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[300, 42, 292, 274, 185, 261, 246],⟨areaIndex (1,3,7),true,(2103/15625)⟩⟩, .regular ⟨.polynomial 26,[301, 255, 25, 274, 300, 6, 243],⟨areaIndex (0,7,8),true,(3191/31250)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(3191/31250)⟩, ⟨areaIndex (1,3,7),true,(2103/15625)⟩, ⟨areaIndex (1,4,8),true,(177183/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(226263/1000000)⟩, ⟨areaIndex (0,2,7),true,(18113/125000)⟩, ⟨areaIndex (5,7,8),true,(21233/200000)⟩,
   ⟨areaIndex (7,8,9),true,(110883/1000000)⟩, ⟨areaIndex (3,7,8),true,(4543/40000)⟩, ⟨areaIndex (1,5,8),true,(157281/500000)⟩,
   ⟨areaIndex (0,5,8),true,(149087/500000)⟩, ⟨areaIndex (1,4,7),true,(98867/500000)⟩, ⟨areaIndex (0,4,8),true,(2799/15625)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 29,[294, 0, 7],⟨areaIndex (0,3,8),true,(308687/1000000)⟩⟩, .regular ⟨.polynomial 31,[2, 276, 8],⟨areaIndex (1,3,8),true,(341167/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[16, 272, 15],⟨areaIndex (2,3,4),true,(474423/1000000)⟩⟩, .regular ⟨.polynomial 34,[271, 269, 8],⟨areaIndex (2,5,8),true,(58433/200000)⟩⟩,
   .regular ⟨.polynomial 35,[17, 11, 260],⟨areaIndex (3,4,7),true,(313247/1000000)⟩⟩, .regular ⟨.polynomial 36,[266, 12, 10],⟨areaIndex (3,5,7),true,(15637/50000)⟩⟩,
   .regular ⟨.polynomial 57,[262, 260, 12],⟨areaIndex (4,7,9),true,(296883/1000000)⟩⟩, .support 58 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [27, 35] ⟨areaIndex (1,2,3),true,(19323/125000)⟩,
   .regular ⟨.polynomial 37,[32],⟨areaIndex (3,4,5),false,(35923/125000)⟩⟩, .regular ⟨.polynomial 38,[6],⟨areaIndex (2,4,5),false,(525577/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[26],⟨areaIndex (2,3,4),false,(137519/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[261, 6, 43, 305, 244, 23, 287],⟨areaIndex (1,7,9),true,(6649/40000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(6649/40000)⟩, ⟨areaIndex (2,3,4),false,(137519/200000)⟩, ⟨areaIndex (2,4,5),false,(525577/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(35923/125000)⟩, ⟨areaIndex (1,2,3),true,(19323/125000)⟩, ⟨areaIndex (4,7,9),true,(296883/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(15637/50000)⟩, ⟨areaIndex (3,4,7),true,(313247/1000000)⟩, ⟨areaIndex (2,5,8),true,(58433/200000)⟩,
   ⟨areaIndex (2,3,4),true,(474423/1000000)⟩, ⟨areaIndex (1,3,8),true,(341167/1000000)⟩, ⟨areaIndex (0,3,8),true,(308687/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[261, 273, 21, 11, 261],⟨areaIndex (0,5,8),false,(239251/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[262, 274, 22, 12, 310, 37],⟨areaIndex (2,3,8),true,(68877/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[263, 275, 23, 13, 40, 279],⟨areaIndex (3,4,8),true,(10677/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[44, 22, 15, 309, 318, 7, 35],⟨areaIndex (1,2,7),true,(30651/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[46, 282, 291, 0, 294, 32, 273],⟨areaIndex (4,5,7),true,(126473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[261, 2, 19, 15, 300, 290, 32],⟨areaIndex (2,8,9),true,(51619/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[46, 25, 293, 19, 319, 44, 29],⟨areaIndex (0,4,7),true,(223301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[47, 26, 294, 20, 319, 44, 28],⟨areaIndex (0,5,7),true,(6167/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[9, 5, 290, 6, 267, 266],⟨areaIndex (1,2,8),false,(8057/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[223, 282, 17, 7, 318, 270],⟨areaIndex (0,3,8),false,(481577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[224, 283, 18, 8, 14, 265],⟨areaIndex (1,3,8),false,(276919/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 6, 291, 294, 12, 14],⟨areaIndex (3,4,7),false,(49511/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(49511/100000)⟩, ⟨areaIndex (1,3,8),false,(276919/500000)⟩, ⟨areaIndex (0,3,8),false,(481577/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(8057/12500)⟩, ⟨areaIndex (0,5,7),true,(6167/25000)⟩, ⟨areaIndex (0,4,7),true,(223301/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(51619/250000)⟩, ⟨areaIndex (4,5,7),true,(126473/1000000)⟩, ⟨areaIndex (1,2,7),true,(30651/200000)⟩,
   ⟨areaIndex (3,4,8),true,(10677/100000)⟩, ⟨areaIndex (2,3,8),true,(68877/250000)⟩, ⟨areaIndex (0,5,8),false,(239251/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 39,[24, 280],⟨areaIndex (0,3,4),true,(350981/500000)⟩⟩, .regular ⟨.polynomial 40,[25, 30],⟨areaIndex (0,3,5),true,(715127/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[292, 33],⟨areaIndex (2,3,5),true,(28537/40000)⟩⟩, .regular ⟨.polynomial 42,[31, 8, 298],⟨areaIndex (0,2,4),true,(92241/200000)⟩⟩,
   .regular ⟨.polynomial 2,[277, 322, 8],⟨areaIndex (3,5,7),false,(540509/1000000)⟩⟩, .regular ⟨.polynomial 43,[13, 39, 300],⟨areaIndex (1,2,4),true,(443989/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 305, 296],⟨areaIndex (1,2,8),true,(67851/200000)⟩⟩, .regular ⟨.polynomial 62,[29, 39, 292],⟨areaIndex (1,3,5),true,(748729/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[307, 20, 38],⟨areaIndex (1,8,9),true,(92527/250000)⟩⟩, .regular ⟨.polynomial 46,[19, 303, 18],⟨areaIndex (2,3,4),true,(237639/500000)⟩⟩,
   .regular ⟨.polynomial 47,[305, 302, 17],⟨areaIndex (2,4,5),true,(312473/1000000)⟩⟩, .regular ⟨.polynomial 48,[305, 17, 289],⟨areaIndex (2,4,9),true,(98119/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(98119/250000)⟩, ⟨areaIndex (2,4,5),true,(312473/1000000)⟩, ⟨areaIndex (2,3,4),true,(237639/500000)⟩,
   ⟨areaIndex (1,8,9),true,(92527/250000)⟩, ⟨areaIndex (1,3,5),true,(748729/1000000)⟩, ⟨areaIndex (1,2,8),true,(67851/200000)⟩,
   ⟨areaIndex (1,2,4),true,(443989/1000000)⟩, ⟨areaIndex (3,5,7),false,(540509/1000000)⟩, ⟨areaIndex (0,2,4),true,(92241/200000)⟩,
   ⟨areaIndex (2,3,5),true,(28537/40000)⟩, ⟨areaIndex (0,3,5),true,(715127/1000000)⟩, ⟨areaIndex (0,3,4),true,(350981/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 11,[333, 297, 35, 9, 285],⟨areaIndex (2,3,8),true,(275791/1000000)⟩⟩, .regular ⟨.polynomial 12,[12, 298, 36, 302, 286],⟨areaIndex (3,4,8),true,(3337/31250)⟩⟩,
   .regular ⟨.polynomial 50,[30, 301, 320, 311, 27],⟨areaIndex (1,3,9),true,(57387/500000)⟩⟩, .regular ⟨.polynomial 51,[14, 295, 20, 1, 15],⟨areaIndex (0,4,8),true,(36003/200000)⟩⟩,
   .regular ⟨.polynomial 17,[296, 342, 315, 15, 42, 334, 18],⟨areaIndex (1,4,7),true,(49739/250000)⟩⟩, .regular ⟨.polynomial 54,[15, 311, 302, 13, 40, 6, 30],⟨areaIndex (0,5,8),true,(37423/125000)⟩⟩,
   .regular ⟨.polynomial 60,[10, 312, 303, 12, 40, 7, 31],⟨areaIndex (1,5,8),true,(316361/1000000)⟩⟩, .regular ⟨.polynomial 55,[44, 313, 318, 9, 41, 314, 289],⟨areaIndex (3,7,8),true,(56973/500000)⟩⟩,
   .regular ⟨.polynomial 56,[319, 8, 11, 315, 32, 314, 290],⟨areaIndex (7,8,9),true,(111283/1000000)⟩⟩, .regular ⟨.polynomial 61,[39, 315, 1, 10, 306, 316, 34],⟨areaIndex (5,7,8),true,(106659/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[348, 314, 20, 30, 346, 49, 289],⟨areaIndex (0,2,7),true,(146127/1000000)⟩⟩, .regular ⟨.polynomial 22,[21, 313, 308, 0, 46, 315, 34],⟨areaIndex (2,3,7),true,(45477/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(45477/200000)⟩, ⟨areaIndex (0,2,7),true,(146127/1000000)⟩, ⟨areaIndex (5,7,8),true,(106659/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(111283/1000000)⟩, ⟨areaIndex (3,7,8),true,(56973/500000)⟩, ⟨areaIndex (1,5,8),true,(316361/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(37423/125000)⟩, ⟨areaIndex (1,4,7),true,(49739/250000)⟩, ⟨areaIndex (0,4,8),true,(36003/200000)⟩,
   ⟨areaIndex (1,3,9),true,(57387/500000)⟩, ⟨areaIndex (3,4,8),true,(3337/31250)⟩, ⟨areaIndex (2,3,8),true,(275791/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 24,[7, 309, 304, 16, 323, 313, 19],⟨areaIndex (1,4,8),true,(8953/50000)⟩⟩, .regular ⟨.polynomial 25,[351, 42, 343, 325, 236, 312, 297],⟨areaIndex (1,3,7),true,(33687/250000)⟩⟩,
   .regular ⟨.polynomial 26,[352, 306, 25, 325, 351, 6, 294],⟨areaIndex (0,7,8),true,(102169/1000000)⟩⟩, .regular ⟨.polynomial 29,[345, 0, 7],⟨areaIndex (0,3,8),true,(61823/200000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 327, 8],⟨areaIndex (1,3,8),true,(170847/500000)⟩⟩, .regular ⟨.polynomial 32,[16, 323, 15],⟨areaIndex (2,3,4),true,(19023/40000)⟩⟩,
   .regular ⟨.polynomial 34,[322, 320, 8],⟨areaIndex (2,5,8),true,(292659/1000000)⟩⟩, .regular ⟨.polynomial 35,[17, 11, 311],⟨areaIndex (3,4,7),true,(31373/100000)⟩⟩,
   .regular ⟨.polynomial 36,[317, 12, 10],⟨areaIndex (3,5,7),true,(62721/200000)⟩⟩, .regular ⟨.polynomial 57,[313, 311, 12],⟨areaIndex (4,7,9),true,(297283/1000000)⟩⟩,
   .support 58 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [27, 35] ⟨areaIndex (1,2,3),true,(155587/1000000)⟩, .regular ⟨.polynomial 37,[32],⟨areaIndex (3,4,5),false,(11463/40000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(11463/40000)⟩, ⟨areaIndex (1,2,3),true,(155587/1000000)⟩, ⟨areaIndex (4,7,9),true,(297283/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(62721/200000)⟩, ⟨areaIndex (3,4,7),true,(31373/100000)⟩, ⟨areaIndex (2,5,8),true,(292659/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(19023/40000)⟩, ⟨areaIndex (1,3,8),true,(170847/500000)⟩, ⟨areaIndex (0,3,8),true,(61823/200000)⟩,
   ⟨areaIndex (0,7,8),true,(102169/1000000)⟩, ⟨areaIndex (1,3,7),true,(33687/250000)⟩, ⟨areaIndex (1,4,8),true,(8953/50000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 38,[6],⟨areaIndex (2,4,5),false,(20977/40000)⟩⟩, .regular ⟨.polynomial 38,[26],⟨areaIndex (2,3,4),false,(687527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[312, 6, 43, 356, 295, 23, 338],⟨areaIndex (1,7,9),true,(166331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[312, 324, 21, 11, 312],⟨areaIndex (0,5,8),false,(239037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[313, 325, 22, 12, 361, 37],⟨areaIndex (2,3,8),true,(138069/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[314, 326, 23, 13, 40, 330],⟨areaIndex (3,4,8),true,(106829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[44, 22, 15, 360, 369, 7, 35],⟨areaIndex (1,2,7),true,(153833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[46, 333, 342, 0, 345, 32, 324],⟨areaIndex (4,5,7),true,(126493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[312, 2, 19, 15, 351, 341, 32],⟨areaIndex (2,8,9),true,(103709/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[46, 25, 344, 19, 370, 44, 29],⟨areaIndex (0,4,7),true,(5597/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[47, 26, 345, 20, 370, 44, 28],⟨areaIndex (0,5,7),true,(247679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[9, 5, 341, 6, 318, 317],⟨areaIndex (1,2,8),false,(2014/3125)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(2014/3125)⟩, ⟨areaIndex (0,5,7),true,(247679/1000000)⟩, ⟨areaIndex (0,4,7),true,(5597/25000)⟩,
   ⟨areaIndex (2,8,9),true,(103709/500000)⟩, ⟨areaIndex (4,5,7),true,(126493/1000000)⟩, ⟨areaIndex (1,2,7),true,(153833/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(106829/1000000)⟩, ⟨areaIndex (2,3,8),true,(138069/500000)⟩, ⟨areaIndex (0,5,8),false,(239037/500000)⟩,
   ⟨areaIndex (1,7,9),true,(166331/1000000)⟩, ⟨areaIndex (2,3,4),false,(687527/1000000)⟩, ⟨areaIndex (2,4,5),false,(20977/40000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[274, 333, 17, 7, 369, 321],⟨areaIndex (0,3,8),false,(481097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[275, 334, 18, 8, 14, 316],⟨areaIndex (1,3,8),false,(138299/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 6, 342, 345, 12, 14],⟨areaIndex (3,4,7),false,(989/2000)⟩⟩, .regular ⟨.polynomial 39,[24, 331],⟨areaIndex (0,3,4),true,(702019/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[25, 30],⟨areaIndex (0,3,5),true,(357839/500000)⟩⟩, .regular ⟨.polynomial 59,[343, 33],⟨areaIndex (2,3,5),true,(178449/250000)⟩⟩,
   .regular ⟨.polynomial 42,[31, 8, 349],⟨areaIndex (0,2,4),true,(463007/1000000)⟩⟩, .regular ⟨.polynomial 2,[328, 373, 8],⟨areaIndex (3,5,7),false,(53951/100000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 39, 351],⟨areaIndex (1,2,4),true,(445789/1000000)⟩⟩, .regular ⟨.polynomial 44,[14, 356, 347],⟨areaIndex (1,2,8),true,(339833/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[29, 39, 343],⟨areaIndex (1,3,5),true,(150211/200000)⟩⟩, .regular ⟨.polynomial 45,[358, 20, 38],⟨areaIndex (1,8,9),true,(185307/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(185307/500000)⟩, ⟨areaIndex (1,3,5),true,(150211/200000)⟩, ⟨areaIndex (1,2,8),true,(339833/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(445789/1000000)⟩, ⟨areaIndex (3,5,7),false,(53951/100000)⟩, ⟨areaIndex (0,2,4),true,(463007/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(178449/250000)⟩, ⟨areaIndex (0,3,5),true,(357839/500000)⟩, ⟨areaIndex (0,3,4),true,(702019/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(989/2000)⟩, ⟨areaIndex (1,3,8),false,(138299/250000)⟩, ⟨areaIndex (0,3,8),false,(481097/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 46,[19, 354, 18],⟨areaIndex (2,3,4),true,(475967/1000000)⟩⟩, .regular ⟨.polynomial 47,[356, 353, 17],⟨areaIndex (2,4,5),true,(312493/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[356, 17, 340],⟨areaIndex (2,4,9),true,(196709/500000)⟩⟩, .regular ⟨.polynomial 11,[384, 348, 35, 9, 336],⟨areaIndex (2,3,8),true,(69067/250000)⟩⟩,
   .regular ⟨.polynomial 12,[12, 349, 36, 353, 337],⟨areaIndex (3,4,8),true,(21367/200000)⟩⟩, .regular ⟨.polynomial 50,[30, 352, 371, 362, 27],⟨areaIndex (1,3,9),true,(114921/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[14, 346, 20, 1, 15],⟨areaIndex (0,4,8),true,(45099/250000)⟩⟩, .regular ⟨.polynomial 17,[347, 393, 366, 15, 42, 385, 18],⟨areaIndex (1,4,7),true,(24941/125000)⟩⟩,
   .regular ⟨.polynomial 54,[15, 362, 353, 13, 40, 6, 30],⟨areaIndex (0,5,8),true,(59987/200000)⟩⟩, .regular ⟨.polynomial 60,[10, 363, 354, 12, 40, 7, 31],⟨areaIndex (1,5,8),true,(317199/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[44, 364, 369, 9, 41, 365, 340],⟨areaIndex (3,7,8),true,(114111/1000000)⟩⟩, .regular ⟨.polynomial 56,[370, 8, 11, 366, 32, 365, 341],⟨areaIndex (7,8,9),true,(111469/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(111469/1000000)⟩, ⟨areaIndex (3,7,8),true,(114111/1000000)⟩, ⟨areaIndex (1,5,8),true,(317199/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(59987/200000)⟩, ⟨areaIndex (1,4,7),true,(24941/125000)⟩, ⟨areaIndex (0,4,8),true,(45099/250000)⟩,
   ⟨areaIndex (1,3,9),true,(114921/1000000)⟩, ⟨areaIndex (3,4,8),true,(21367/200000)⟩, ⟨areaIndex (2,3,8),true,(69067/250000)⟩,
   ⟨areaIndex (2,4,9),true,(196709/500000)⟩, ⟨areaIndex (2,4,5),true,(312493/1000000)⟩, ⟨areaIndex (2,3,4),true,(475967/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 61,[39, 366, 1, 10, 357, 367, 34],⟨areaIndex (5,7,8),true,(21373/200000)⟩⟩, .regular ⟨.polynomial 21,[399, 365, 20, 30, 397, 49, 340],⟨areaIndex (0,2,7),true,(29347/200000)⟩⟩,
   .regular ⟨.polynomial 22,[21, 364, 359, 0, 46, 366, 34],⟨areaIndex (2,3,7),true,(227897/1000000)⟩⟩, .regular ⟨.polynomial 24,[7, 360, 355, 16, 374, 364, 19],⟨areaIndex (1,4,8),true,(179891/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[402, 42, 394, 376, 287, 363, 348],⟨areaIndex (1,3,7),true,(134817/1000000)⟩⟩, .regular ⟨.polynomial 26,[403, 357, 25, 376, 402, 6, 345],⟨areaIndex (0,7,8),true,(51097/500000)⟩⟩,
   .regular ⟨.polynomial 29,[396, 0, 7],⟨areaIndex (0,3,8),true,(61861/200000)⟩⟩, .regular ⟨.polynomial 31,[2, 378, 8],⟨areaIndex (1,3,8),true,(42741/125000)⟩⟩,
   .regular ⟨.polynomial 32,[16, 374, 15],⟨areaIndex (2,3,4),true,(476103/1000000)⟩⟩, .regular ⟨.polynomial 34,[373, 371, 8],⟨areaIndex (2,5,8),true,(58573/200000)⟩⟩,
   .regular ⟨.polynomial 35,[17, 11, 362],⟨areaIndex (3,4,7),true,(156973/500000)⟩⟩, .regular ⟨.polynomial 36,[368, 12, 10],⟨areaIndex (3,5,7),true,(39247/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(39247/125000)⟩, ⟨areaIndex (3,4,7),true,(156973/500000)⟩, ⟨areaIndex (2,5,8),true,(58573/200000)⟩,
   ⟨areaIndex (2,3,4),true,(476103/1000000)⟩, ⟨areaIndex (1,3,8),true,(42741/125000)⟩, ⟨areaIndex (0,3,8),true,(61861/200000)⟩,
   ⟨areaIndex (0,7,8),true,(51097/500000)⟩, ⟨areaIndex (1,3,7),true,(134817/1000000)⟩, ⟨areaIndex (1,4,8),true,(179891/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(227897/1000000)⟩, ⟨areaIndex (0,2,7),true,(29347/200000)⟩, ⟨areaIndex (5,7,8),true,(21373/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 57,[364, 362, 12],⟨areaIndex (4,7,9),true,(297469/1000000)⟩⟩, .support 58 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [27, 35] ⟨areaIndex (1,2,3),true,(31213/200000)⟩,
   .regular ⟨.polynomial 37,[32],⟨areaIndex (3,4,5),false,(71551/250000)⟩⟩, .regular ⟨.polynomial 38,[6],⟨areaIndex (2,4,5),false,(523897/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[26],⟨areaIndex (2,3,4),false,(687507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[363, 6, 43, 407, 346, 23, 389],⟨areaIndex (1,7,9),true,(166383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[363, 375, 21, 11, 363],⟨areaIndex (0,5,8),false,(119471/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[364, 376, 22, 12, 412, 37],⟨areaIndex (2,3,8),true,(276423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[365, 377, 23, 13, 40, 381],⟨areaIndex (3,4,8),true,(21371/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[44, 22, 15, 411, 420, 7, 35],⟨areaIndex (1,2,7),true,(154111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[46, 384, 393, 0, 396, 32, 375],⟨areaIndex (4,5,7),true,(253/2000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[363, 2, 19, 15, 402, 392, 32],⟨areaIndex (2,8,9),true,(207857/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(207857/1000000)⟩, ⟨areaIndex (4,5,7),true,(253/2000)⟩, ⟨areaIndex (1,2,7),true,(154111/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(21371/200000)⟩, ⟨areaIndex (2,3,8),true,(276423/1000000)⟩, ⟨areaIndex (0,5,8),false,(119471/250000)⟩,
   ⟨areaIndex (1,7,9),true,(166383/1000000)⟩, ⟨areaIndex (2,3,4),false,(687507/1000000)⟩, ⟨areaIndex (2,4,5),false,(523897/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(71551/250000)⟩, ⟨areaIndex (1,2,3),true,(31213/200000)⟩, ⟨areaIndex (4,7,9),true,(297469/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[46, 25, 395, 19, 421, 44, 29],⟨areaIndex (0,4,7),true,(224129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[47, 26, 396, 20, 421, 44, 28],⟨areaIndex (0,5,7),true,(15507/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[9, 5, 392, 6, 369, 368],⟨areaIndex (1,2,8),false,(644447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[325, 384, 17, 7, 420, 372],⟨areaIndex (0,3,8),false,(480897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[326, 385, 18, 8, 14, 367],⟨areaIndex (1,3,8),false,(276461/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 6, 393, 396, 12, 14],⟨areaIndex (3,4,7),false,(494227/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[24, 382],⟨areaIndex (0,3,4),true,(175511/250000)⟩⟩, .regular ⟨.polynomial 40,[25, 30],⟨areaIndex (0,3,5),true,(715909/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[394, 33],⟨areaIndex (2,3,5),true,(713961/1000000)⟩⟩, .regular ⟨.polynomial 42,[31, 8, 400],⟨areaIndex (0,2,4),true,(57983/125000)⟩⟩,
   .regular ⟨.polynomial 2,[379, 424, 8],⟨areaIndex (3,5,7),false,(539077/1000000)⟩⟩, .regular ⟨.polynomial 43,[13, 39, 402],⟨areaIndex (1,2,4),true,(446639/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(446639/1000000)⟩, ⟨areaIndex (3,5,7),false,(539077/1000000)⟩, ⟨areaIndex (0,2,4),true,(57983/125000)⟩,
   ⟨areaIndex (2,3,5),true,(713961/1000000)⟩, ⟨areaIndex (0,3,5),true,(715909/1000000)⟩, ⟨areaIndex (0,3,4),true,(175511/250000)⟩,
   ⟨areaIndex (3,4,7),false,(494227/1000000)⟩, ⟨areaIndex (1,3,8),false,(276461/500000)⟩, ⟨areaIndex (0,3,8),false,(480897/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(644447/1000000)⟩, ⟨areaIndex (0,5,7),true,(15507/62500)⟩, ⟨areaIndex (0,4,7),true,(224129/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 44,[14, 407, 398],⟨areaIndex (1,2,8),true,(340111/1000000)⟩⟩, .regular ⟨.polynomial 62,[29, 39, 394],⟨areaIndex (1,3,5),true,(752127/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[409, 20, 38],⟨areaIndex (1,8,9),true,(92713/250000)⟩⟩, .regular ⟨.polynomial 46,[19, 405, 18],⟨areaIndex (2,3,4),true,(238139/500000)⟩⟩,
   .regular ⟨.polynomial 47,[407, 404, 17],⟨areaIndex (2,4,5),true,(5/16)⟩⟩, .regular ⟨.polynomial 48,[407, 17, 391],⟨areaIndex (2,4,9),true,(393857/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[435, 399, 35, 9, 387],⟨areaIndex (2,3,8),true,(276481/1000000)⟩⟩, .regular ⟨.polynomial 12,[12, 400, 36, 404, 388],⟨areaIndex (3,4,8),true,(53429/500000)⟩⟩,
   .regular ⟨.polynomial 50,[30, 403, 422, 413, 27],⟨areaIndex (1,3,9),true,(114989/1000000)⟩⟩, .regular ⟨.polynomial 51,[14, 397, 20, 1, 15],⟨areaIndex (0,4,8),true,(45141/250000)⟩⟩,
   .regular ⟨.polynomial 17,[398, 444, 417, 15, 42, 436, 18],⟨areaIndex (1,4,7),true,(199777/1000000)⟩⟩, .regular ⟨.polynomial 54,[15, 413, 404, 13, 40, 6, 30],⟨areaIndex (0,5,8),true,(300181/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(300181/1000000)⟩, ⟨areaIndex (1,4,7),true,(199777/1000000)⟩, ⟨areaIndex (0,4,8),true,(45141/250000)⟩,
   ⟨areaIndex (1,3,9),true,(114989/1000000)⟩, ⟨areaIndex (3,4,8),true,(53429/500000)⟩, ⟨areaIndex (2,3,8),true,(276481/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(393857/1000000)⟩, ⟨areaIndex (2,4,5),true,(5/16)⟩, ⟨areaIndex (2,3,4),true,(238139/500000)⟩,
   ⟨areaIndex (1,8,9),true,(92713/250000)⟩, ⟨areaIndex (1,3,5),true,(752127/1000000)⟩, ⟨areaIndex (1,2,8),true,(340111/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 60,[10, 414, 405, 12, 40, 7, 31],⟨areaIndex (1,5,8),true,(158789/500000)⟩⟩, .regular ⟨.polynomial 55,[44, 415, 420, 9, 41, 416, 391],⟨areaIndex (3,7,8),true,(14273/125000)⟩⟩,
   .regular ⟨.polynomial 56,[421, 8, 11, 417, 32, 416, 392],⟨areaIndex (7,8,9),true,(111557/1000000)⟩⟩, .regular ⟨.polynomial 61,[39, 417, 1, 10, 408, 418, 34],⟨areaIndex (5,7,8),true,(106953/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[450, 416, 20, 30, 448, 49, 391],⟨areaIndex (0,2,7),true,(7351/50000)⟩⟩, .regular ⟨.polynomial 22,[21, 415, 410, 0, 46, 417, 34],⟨areaIndex (2,3,7),true,(73/320)⟩⟩,
   .regular ⟨.polynomial 24,[7, 411, 406, 16, 425, 415, 19],⟨areaIndex (1,4,8),true,(180263/1000000)⟩⟩, .regular ⟨.polynomial 25,[453, 42, 445, 427, 338, 414, 399],⟨areaIndex (1,3,7),true,(2107/15625)⟩⟩,
   .regular ⟨.polynomial 26,[454, 408, 25, 427, 453, 6, 396],⟨areaIndex (0,7,8),true,(20441/200000)⟩⟩, .regular ⟨.polynomial 29,[447, 0, 7],⟨areaIndex (0,3,8),true,(309389/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 429, 8],⟨areaIndex (1,3,8),true,(21377/62500)⟩⟩, .regular ⟨.polynomial 63,[430, 41, 8],⟨areaIndex (1,8,9),true,(18547/50000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(18547/50000)⟩, ⟨areaIndex (1,3,8),true,(21377/62500)⟩, ⟨areaIndex (0,3,8),true,(309389/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(20441/200000)⟩, ⟨areaIndex (1,3,7),true,(2107/15625)⟩, ⟨areaIndex (1,4,8),true,(180263/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(73/320)⟩, ⟨areaIndex (0,2,7),true,(7351/50000)⟩, ⟨areaIndex (5,7,8),true,(106953/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(111557/1000000)⟩, ⟨areaIndex (3,7,8),true,(14273/125000)⟩, ⟨areaIndex (1,5,8),true,(158789/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 32,[17, 426, 16],⟨areaIndex (2,3,4),true,(476339/1000000)⟩⟩, .regular ⟨.polynomial 34,[425, 423, 9],⟨areaIndex (2,5,8),true,(292953/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[18, 12, 414],⟨areaIndex (3,4,7),true,(157021/500000)⟩⟩, .regular ⟨.polynomial 36,[420, 13, 11],⟨areaIndex (3,5,7),true,(314137/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[416, 414, 13],⟨areaIndex (4,7,9),true,(297557/1000000)⟩⟩, .support 58 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [28, 36] ⟨areaIndex (1,2,3),true,(39071/250000)⟩,
   .regular ⟨.polynomial 37,[33],⟨areaIndex (3,4,5),false,(286039/1000000)⟩⟩, .regular ⟨.polynomial 38,[6],⟨areaIndex (2,4,5),false,(523661/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[27],⟨areaIndex (2,3,4),false,(11/16)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[415, 6, 44, 459, 398, 24, 441],⟨areaIndex (1,7,9),true,(83203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[415, 427, 22, 12, 415],⟨areaIndex (0,5,8),false,(2389/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[416, 428, 23, 13, 464, 38],⟨areaIndex (2,3,8),true,(276549/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(276549/1000000)⟩, ⟨areaIndex (0,5,8),false,(2389/5000)⟩, ⟨areaIndex (1,7,9),true,(83203/500000)⟩,
   ⟨areaIndex (2,3,4),false,(11/16)⟩, ⟨areaIndex (2,4,5),false,(523661/1000000)⟩, ⟨areaIndex (3,4,5),false,(286039/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(39071/250000)⟩, ⟨areaIndex (4,7,9),true,(297557/1000000)⟩, ⟨areaIndex (3,5,7),true,(314137/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(157021/500000)⟩, ⟨areaIndex (2,5,8),true,(292953/1000000)⟩, ⟨areaIndex (2,3,4),true,(476339/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[417, 429, 24, 14, 41, 433],⟨areaIndex (3,4,8),true,(106867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[45, 23, 16, 463, 472, 7, 36],⟨areaIndex (1,2,7),true,(77119/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[47, 436, 445, 0, 448, 33, 427],⟨areaIndex (4,5,7),true,(63251/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[415, 2, 20, 16, 454, 444, 33],⟨areaIndex (2,8,9),true,(208059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[47, 26, 447, 20, 473, 45, 30],⟨areaIndex (0,4,7),true,(224237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[48, 27, 448, 21, 473, 45, 29],⟨areaIndex (0,5,7),true,(248299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[416, 428, 18, 23, 477, 426, 425],⟨areaIndex (0,2,8),false,(742627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[10, 6, 445, 7, 422, 421],⟨areaIndex (1,2,8),false,(40277/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[378, 437, 18, 8, 473, 425],⟨areaIndex (0,3,8),false,(120203/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[379, 438, 19, 9, 15, 420],⟨areaIndex (1,3,8),false,(138201/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 7, 446, 449, 13, 15],⟨areaIndex (3,4,7),false,(247053/500000)⟩⟩, .regular ⟨.polynomial 39,[26, 435],⟨areaIndex (0,3,4),true,(140411/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(140411/200000)⟩, ⟨areaIndex (3,4,7),false,(247053/500000)⟩, ⟨areaIndex (1,3,8),false,(138201/250000)⟩,
   ⟨areaIndex (0,3,8),false,(120203/250000)⟩, ⟨areaIndex (1,2,8),false,(40277/62500)⟩, ⟨areaIndex (0,2,8),false,(742627/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(248299/1000000)⟩, ⟨areaIndex (0,4,7),true,(224237/1000000)⟩, ⟨areaIndex (2,8,9),true,(208059/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(63251/500000)⟩, ⟨areaIndex (1,2,7),true,(77119/500000)⟩, ⟨areaIndex (3,4,8),true,(106867/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 40,[27, 32],⟨areaIndex (0,3,5),true,(89501/125000)⟩⟩, .regular ⟨.polynomial 59,[447, 35],⟨areaIndex (2,3,5),true,(357017/500000)⟩⟩,
   .regular ⟨.polynomial 42,[33, 9, 453],⟨areaIndex (0,2,4),true,(464257/1000000)⟩⟩, .regular ⟨.polynomial 2,[432, 477, 9],⟨areaIndex (3,5,7),false,(53889/100000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 459, 450],⟨areaIndex (1,2,8),true,(170119/500000)⟩⟩, .regular ⟨.polynomial 62,[30, 40, 446],⟨areaIndex (1,3,5),true,(75261/100000)⟩⟩,
   .regular ⟨.polynomial 45,[461, 20, 39],⟨areaIndex (1,8,9),true,(370963/1000000)⟩⟩, .regular ⟨.polynomial 46,[19, 457, 18],⟨areaIndex (2,3,4),true,(7444/15625)⟩⟩,
   .regular ⟨.polynomial 47,[459, 456, 17],⟨areaIndex (2,4,5),true,(156251/500000)⟩⟩, .regular ⟨.polynomial 48,[459, 17, 443],⟨areaIndex (2,4,9),true,(394059/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[487, 453, 10, 463, 25],⟨areaIndex (0,3,9),true,(12773/100000)⟩⟩, .regular ⟨.polynomial 12,[11, 452, 37, 456, 440],⟨areaIndex (3,4,8),true,(26717/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(26717/250000)⟩, ⟨areaIndex (0,3,9),true,(12773/100000)⟩, ⟨areaIndex (2,4,9),true,(394059/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(156251/500000)⟩, ⟨areaIndex (2,3,4),true,(7444/15625)⟩, ⟨areaIndex (1,8,9),true,(370963/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(75261/100000)⟩, ⟨areaIndex (1,2,8),true,(170119/500000)⟩, ⟨areaIndex (3,5,7),false,(53889/100000)⟩,
   ⟨areaIndex (0,2,4),true,(464257/1000000)⟩, ⟨areaIndex (2,3,5),true,(357017/500000)⟩, ⟨areaIndex (0,3,5),true,(89501/125000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 50,[30, 455, 474, 465, 27],⟨areaIndex (1,3,9),true,(5751/50000)⟩⟩, .regular ⟨.polynomial 51,[13, 449, 20, 1, 14],⟨areaIndex (0,4,8),true,(180639/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[450, 496, 469, 14, 43, 488, 17],⟨areaIndex (1,4,7),true,(99943/500000)⟩⟩, .regular ⟨.polynomial 54,[14, 465, 456, 12, 41, 6, 30],⟨areaIndex (0,5,8),true,(300289/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[44, 466, 471, 8, 41, 467, 442],⟨areaIndex (3,7,8),true,(114217/1000000)⟩⟩, .regular ⟨.polynomial 56,[472, 7, 10, 468, 31, 467, 443],⟨areaIndex (7,8,9),true,(111597/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[38, 468, 1, 9, 459, 469, 33],⟨areaIndex (5,7,8),true,(106991/1000000)⟩⟩, .regular ⟨.polynomial 21,[501, 467, 18, 29, 499, 49, 442],⟨areaIndex (0,2,7),true,(147149/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[19, 466, 461, 0, 46, 468, 33],⟨areaIndex (2,3,7),true,(114113/500000)⟩⟩, .regular ⟨.polynomial 24,[6, 462, 457, 15, 476, 466, 17],⟨areaIndex (1,4,8),true,(45107/250000)⟩⟩,
   .regular ⟨.polynomial 25,[504, 41, 496, 478, 389, 465, 450],⟨areaIndex (1,3,7),true,(8429/62500)⟩⟩, .regular ⟨.polynomial 26,[505, 459, 23, 478, 504, 6, 447],⟨areaIndex (0,7,8),true,(10221/100000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(10221/100000)⟩, ⟨areaIndex (1,3,7),true,(8429/62500)⟩, ⟨areaIndex (1,4,8),true,(45107/250000)⟩,
   ⟨areaIndex (2,3,7),true,(114113/500000)⟩, ⟨areaIndex (0,2,7),true,(147149/1000000)⟩, ⟨areaIndex (5,7,8),true,(106991/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(111597/1000000)⟩, ⟨areaIndex (3,7,8),true,(114217/1000000)⟩, ⟨areaIndex (0,5,8),true,(300289/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(99943/500000)⟩, ⟨areaIndex (0,4,8),true,(180639/1000000)⟩, ⟨areaIndex (1,3,9),true,(5751/50000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 29,[498, 0, 7],⟨areaIndex (0,3,8),true,(309427/1000000)⟩⟩, .regular ⟨.polynomial 64,[35, 10, 476],⟨areaIndex (1,2,4),true,(111781/250000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 481, 9],⟨areaIndex (1,3,8),true,(342081/1000000)⟩⟩, .regular ⟨.polynomial 34,[475, 473, 8],⟨areaIndex (2,5,8),true,(292991/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[16, 11, 464],⟨areaIndex (3,4,7),true,(62817/200000)⟩⟩, .regular ⟨.polynomial 36,[470, 12, 10],⟨areaIndex (3,5,7),true,(9819/31250)⟩⟩,
   .regular ⟨.polynomial 57,[466, 464, 12],⟨areaIndex (4,7,9),true,(297597/1000000)⟩⟩, .support 65 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [5, 47] ⟨areaIndex (1,2,5),true,(109123/500000)⟩,
   .support 58 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [27, 34] ⟨areaIndex (1,2,3),true,(156381/1000000)⟩, .regular ⟨.polynomial 38,[24],⟨areaIndex (2,3,4),false,(343749/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[39, 480, 10, 14, 23, 487, 472],⟨areaIndex (3,7,9),true,(97349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[465, 6, 42, 509, 448, 22, 491],⟨areaIndex (1,7,9),true,(166417/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(166417/1000000)⟩, ⟨areaIndex (3,7,9),true,(97349/1000000)⟩, ⟨areaIndex (2,3,4),false,(343749/500000)⟩,
   ⟨areaIndex (1,2,3),true,(156381/1000000)⟩, ⟨areaIndex (1,2,5),true,(109123/500000)⟩, ⟨areaIndex (4,7,9),true,(297597/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(9819/31250)⟩, ⟨areaIndex (3,4,7),true,(62817/200000)⟩, ⟨areaIndex (2,5,8),true,(292991/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(342081/1000000)⟩, ⟨areaIndex (1,2,4),true,(111781/250000)⟩, ⟨areaIndex (0,3,8),true,(309427/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[465, 477, 20, 11, 465],⟨areaIndex (0,5,8),false,(238881/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[466, 478, 21, 12, 514, 35],⟨areaIndex (2,3,8),true,(55321/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[467, 479, 22, 13, 38, 483],⟨areaIndex (3,4,8),true,(13359/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[42, 22, 15, 513, 522, 6, 34],⟨areaIndex (1,2,7),true,(77147/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[44, 486, 495, 0, 498, 31, 477],⟨areaIndex (4,5,7),true,(126503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[465, 2, 19, 14, 504, 494, 31],⟨areaIndex (2,8,9),true,(208153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[44, 25, 497, 19, 523, 42, 28],⟨areaIndex (0,4,7),true,(44857/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[45, 26, 498, 20, 523, 42, 27],⟨areaIndex (0,5,7),true,(248381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[426, 485, 16, 6, 521, 473],⟨areaIndex (0,3,8),false,(19231/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[427, 486, 17, 7, 12, 468],⟨areaIndex (1,3,8),false,(34547/62500)⟩⟩,
   .regular ⟨.polynomial 39,[22, 482],⟨areaIndex (0,3,4),true,(35103/50000)⟩⟩, .regular ⟨.polynomial 40,[23, 28],⟨areaIndex (0,3,5),true,(716051/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(716051/1000000)⟩, ⟨areaIndex (0,3,4),true,(35103/50000)⟩, ⟨areaIndex (1,3,8),false,(34547/62500)⟩,
   ⟨areaIndex (0,3,8),false,(19231/40000)⟩, ⟨areaIndex (0,5,7),true,(248381/1000000)⟩, ⟨areaIndex (0,4,7),true,(44857/200000)⟩,
   ⟨areaIndex (2,8,9),true,(208153/1000000)⟩, ⟨areaIndex (4,5,7),true,(126503/1000000)⟩, ⟨areaIndex (1,2,7),true,(77147/500000)⟩,
   ⟨areaIndex (3,4,8),true,(13359/125000)⟩, ⟨areaIndex (2,3,8),true,(55321/200000)⟩, ⟨areaIndex (0,5,8),false,(238881/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 59,[494, 31],⟨areaIndex (2,3,5),true,(714067/1000000)⟩⟩, .regular ⟨.polynomial 42,[29, 6, 500],⟨areaIndex (0,2,4),true,(232217/500000)⟩⟩,
   .regular ⟨.polynomial 44,[10, 505, 496],⟨areaIndex (1,2,8),true,(170147/500000)⟩⟩, .regular ⟨.polynomial 45,[506, 15, 33],⟨areaIndex (1,8,9),true,(185507/500000)⟩⟩,
   .regular ⟨.polynomial 46,[14, 502, 13],⟨areaIndex (2,3,4),true,(476477/1000000)⟩⟩, .regular ⟨.polynomial 47,[504, 501, 12],⟨areaIndex (2,4,5),true,(312503/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[504, 12, 488],⟨areaIndex (2,4,9),true,(394153/1000000)⟩⟩, .regular ⟨.polynomial 11,[532, 496, 30, 6, 484],⟨areaIndex (2,3,8),true,(276617/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[536, 7, 8, 24, 479],⟨areaIndex (0,2,5),true,(224893/1000000)⟩⟩, .regular ⟨.polynomial 17,[493, 539, 512, 10, 35, 531, 12],⟨areaIndex (1,4,7),true,(99967/500000)⟩⟩,
   .regular ⟨.polynomial 54,[10, 508, 499, 8, 33, 4, 24],⟨areaIndex (0,5,8),true,(150169/500000)⟩⟩, .regular ⟨.polynomial 55,[36, 509, 514, 6, 32, 510, 485],⟨areaIndex (3,7,8),true,(14279/125000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(14279/125000)⟩, ⟨areaIndex (0,5,8),true,(150169/500000)⟩, ⟨areaIndex (1,4,7),true,(99967/500000)⟩,
   ⟨areaIndex (0,2,5),true,(224893/1000000)⟩, ⟨areaIndex (2,3,8),true,(276617/1000000)⟩, ⟨areaIndex (2,4,9),true,(394153/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(312503/1000000)⟩, ⟨areaIndex (2,3,4),true,(476477/1000000)⟩, ⟨areaIndex (1,8,9),true,(185507/500000)⟩,
   ⟨areaIndex (1,2,8),true,(170147/500000)⟩, ⟨areaIndex (0,2,4),true,(232217/500000)⟩, ⟨areaIndex (2,3,5),true,(714067/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 56,[515, 5, 8, 511, 24, 510, 486],⟨areaIndex (7,8,9),true,(1744/15625)⟩⟩, .regular ⟨.polynomial 61,[31, 511, 1, 7, 502, 512, 27],⟨areaIndex (5,7,8),true,(1672/15625)⟩⟩,
   .regular ⟨.polynomial 21,[544, 510, 14, 22, 542, 41, 485],⟨areaIndex (0,2,7),true,(73603/500000)⟩⟩, .regular ⟨.polynomial 22,[15, 509, 504, 0, 38, 511, 26],⟨areaIndex (2,3,7),true,(228271/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[546, 33, 538, 520, 431, 507, 492],⟨areaIndex (1,3,7),true,(13487/100000)⟩⟩, .regular ⟨.polynomial 26,[547, 501, 18, 520, 546, 5, 489],⟨areaIndex (0,7,8),true,(102213/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[540, 0, 6],⟨areaIndex (0,3,8),true,(61889/200000)⟩⟩, .regular ⟨.polynomial 64,[27, 9, 518],⟨areaIndex (1,2,4),true,(111807/250000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 523, 8],⟨areaIndex (1,3,8),true,(171051/500000)⟩⟩, .regular ⟨.polynomial 63,[524, 33, 8],⟨areaIndex (1,8,9),true,(371033/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 520, 31],⟨areaIndex (2,3,4),true,(476489/1000000)⟩⟩, .regular ⟨.polynomial 35,[32, 11, 507],⟨areaIndex (3,4,7),true,(39263/125000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(39263/125000)⟩, ⟨areaIndex (2,3,4),true,(476489/1000000)⟩, ⟨areaIndex (1,8,9),true,(371033/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(171051/500000)⟩, ⟨areaIndex (1,2,4),true,(111807/250000)⟩, ⟨areaIndex (0,3,8),true,(61889/200000)⟩,
   ⟨areaIndex (0,7,8),true,(102213/1000000)⟩, ⟨areaIndex (1,3,7),true,(13487/100000)⟩, ⟨areaIndex (2,3,7),true,(228271/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(73603/500000)⟩, ⟨areaIndex (5,7,8),true,(1672/15625)⟩, ⟨areaIndex (7,8,9),true,(1744/15625)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 36,[513, 12, 10],⟨areaIndex (3,5,7),true,(982/3125)⟩⟩, .support 58 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [22, 27] ⟨areaIndex (1,2,3),true,(19553/125000)⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,5, false⟩,[503, 1, 30, 548, 503],⟨areaIndex (0,5,7),false,(472949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[504, 516, 16, 8, 504],⟨areaIndex (0,5,8),false,(29859/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[505, 517, 17, 9, 556, 499],⟨areaIndex (1,5,8),false,(105523/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[506, 518, 18, 10, 554, 28],⟨areaIndex (2,3,8),true,(276631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[507, 519, 19, 11, 31, 523],⟨areaIndex (3,4,8),true,(53437/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[34, 19, 13, 553, 562, 5, 28],⟨areaIndex (1,2,7),true,(154319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[34, 20, 535, 15, 560, 32, 21],⟨areaIndex (0,5,7),true,(248417/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(248417/1000000)⟩, ⟨areaIndex (1,2,7),true,(154319/1000000)⟩, ⟨areaIndex (3,4,8),true,(53437/500000)⟩,
   ⟨areaIndex (2,3,8),true,(276631/1000000)⟩, ⟨areaIndex (1,5,8),false,(105523/200000)⟩, ⟨areaIndex (0,5,8),false,(29859/62500)⟩,
   ⟨areaIndex (0,5,7),false,(472949/1000000)⟩, ⟨areaIndex (1,2,3),true,(19553/125000)⟩, ⟨areaIndex (3,5,7),true,(982/3125)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(224893/1000000)⟩, ⟨areaIndex (0,3,4),true,(35103/50000)⟩,
   ⟨areaIndex (0,3,5),true,(716051/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(61889/200000)⟩,
   ⟨areaIndex (0,5,7),true,(248417/1000000)⟩, ⟨areaIndex (0,5,7),false,(472949/1000000)⟩, ⟨areaIndex (0,5,8),true,(150169/500000)⟩,
   ⟨areaIndex (0,5,8),false,(29859/62500)⟩, ⟨areaIndex (1,2,4),true,(111807/250000)⟩, ⟨areaIndex (1,2,4),false,(48513/62500)⟩,
   ⟨areaIndex (1,2,7),true,(154319/1000000)⟩, ⟨areaIndex (1,2,8),true,(170147/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,3,8),true,(171051/500000)⟩, ⟨areaIndex (1,4,7),true,(99967/500000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,5,8),false,(105523/200000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,8,9),true,(371033/1000000)⟩, ⟨areaIndex (2,3,4),true,(476489/1000000)⟩, ⟨areaIndex (2,3,5),true,(714067/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(228271/1000000)⟩, ⟨areaIndex (2,3,8),true,(276631/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(312503/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(39263/125000)⟩, ⟨areaIndex (3,4,8),true,(53437/500000)⟩, ⟨areaIndex (3,5,7),true,(982/3125)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(97349/1000000)⟩]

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
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hsub : exported.all (state41.contains) = true := by decide +kernel
  intro e he
  exact hb42 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RppmppStage0
