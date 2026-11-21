module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rpmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RpmpmmStage0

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
   Bracket.fact (0,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,8,9) false, Bracket.fact (0,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (2,4,8) false, Bracket.fact (5,8,9) false,
   Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (0,3,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(206252339/250000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,3,9),false,(230934688629/500000000000)⟩,
   ⟨areaIndex (2,3,5),false,(480783131/500000000)⟩, ⟨areaIndex (2,3,4),false,(865733549/1000000000)⟩, ⟨areaIndex (1,4,9),false,(894341/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(704013608767/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(48513/62500)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787187/1000000)⟩, ⟨areaIndex (0,3,5),false,(880189/1000000)⟩, ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(105659/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(105659/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(30274035889/125000000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(37775002747/250000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (206252339/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (230934688629/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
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
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (704013608767/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (30274035889/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((1),[(3,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 9 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (3,5,9) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (3,5,9) 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,0,4,5,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨3,0,5,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨7,1,2,3,8⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨7,3,4,5,9⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨9,2,3,4,8⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 0 3 2 4 5 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 0 7 2 3 4 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 1 5 0 2 3 4

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 1 7 2 3 4 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 1 7 2 3 5 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 1 7 2 3 5 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 1 7 3 5 8 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 2 4 0 3 5 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 2 7 0 1 3 4

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 2 7 0 3 4 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 8 0 1 3 4

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 2 8 3 5 7 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 3 5 0 2 4 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 3 5 1 2 4 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 7 8 0 1 3 4

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 7 8 0 3 4 5

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 7 9 0 1 3 5

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,2,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (0,3,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (0,4,7,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (1,2,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (1,3,4,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,3,7,8)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (1,4,7,9)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (2,3,4,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (3,4,7,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (3,5,7,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (4,5,7,9)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (5,7,8,9)

def clause51 : Clause := [(relation51.index facts false).getD []]

def terms52 : SignedPoly := [((-1),[(1,2,8),(2,4,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,4)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms53 : SignedPoly := [((-1),[(0,2,8),(2,4,8)]), ((-1023/1000),[(0,2,8)]), ((1023/1000),[(0,2,4)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms54 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms55 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms56 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms57 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms58 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms59 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation60 : Relation := .fan (0,2,8) 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (1,2,8) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (1,3,5) 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (1,3,8) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (2,4,9) 7

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .fan (3,4,7) 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (4,5,9) 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨7,1,2,4,8⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨7,1,4,5,9⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 1 8 0 2 3 7

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 1 8 0 3 4 7

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 1 8 0 3 5 7

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 3 7 0 1 2 4

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 3 7 0 1 2 5

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 3 7 0 1 5 9

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 7 8 2 3 5 9

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .affine (0,1,3,7)

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .affine (1,3,5,8)

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .affine (4,5,8,9)

def clause83 : Clause := [(relation83.index facts true).getD []]

def terms84 : SignedPoly := [((-1),[(2,4,9),(4,5,9)]), ((1023/1000),[(2,4,9)]), ((-1023/1000),[(2,5,9)])]

def clause84 : Clause := [(terms84.index facts).getD []]

theorem clause84_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause84).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms84 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms84,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms85 : SignedPoly := [((0),[]), ((1),[(0,4,5)]), ((-1),[(0,1,5)])]

def clause85 : Clause := [(terms85.index facts).getD []]

theorem clause85_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause85).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms85 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.1
  norm_num [terms85,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation86 : Relation := .plucker ⟨3,0,1,2,4⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .plucker ⟨8,0,3,4,5⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .affine (0,7,8,9)

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .fan (0,4,9) 7

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .affine (0,5,8,9)

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .affine (1,2,4,8)

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .fan (3,4,9) 8

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .six 4 9 1 3 7 8

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .fan (1,3,4) 8

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .affine (1,7,8,9)

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .affine (3,4,8,9)

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .affine (3,5,7,9)

def clause101 : Clause := [(relation101.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   clause52_holds S hs,
   clause53_holds S hs,
   clause54_holds S hs,
   clause55_holds S hs,
   clause56_holds S hs,
   clause57_holds S hs,
   clause58_holds S hs,
   clause59_holds S hs,
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   clause84_holds S hs,
   clause85_holds S hs,
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 15],⟨areaIndex (3,7,8),false,(5629/25000)⟩⟩, .regular ⟨.polynomial 1,[15, 49, 27],⟨areaIndex (0,4,8),false,(4769/10000)⟩⟩,
   .regular ⟨.polynomial 2,[15, 50, 26],⟨areaIndex (0,5,8),false,(508189/1000000)⟩⟩, .regular ⟨.polynomial 3,[7, 34, 29],⟨areaIndex (2,3,8),false,(246867/500000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 29, 21],⟨areaIndex (3,7,9),false,(45301/100000)⟩⟩, .regular ⟨.polynomial 5,[5, 29, 21],⟨areaIndex (3,8,9),false,(45301/100000)⟩⟩,
   .regular ⟨.polynomial 6,[49, 40, 47, 41, 16],⟨areaIndex (2,5,9),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 7,[64, 34, 56, 47, 21],⟨areaIndex (1,3,7),true,(12569/100000)⟩⟩,
   .regular ⟨.polynomial 8,[61, 35, 57, 44, 22],⟨areaIndex (2,3,7),true,(155629/1000000)⟩⟩, .regular ⟨.polynomial 9,[62, 35, 57, 45, 23],⟨areaIndex (2,3,8),true,(254623/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[63, 33, 60, 44, 13],⟨areaIndex (0,3,9),true,(241921/1000000)⟩⟩, .regular ⟨.polynomial 11,[62, 35, 59, 39, 24],⟨areaIndex (3,4,8),true,(51403/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(51403/500000)⟩, ⟨areaIndex (0,3,9),true,(241921/1000000)⟩, ⟨areaIndex (2,3,8),true,(254623/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(155629/1000000)⟩, ⟨areaIndex (1,3,7),true,(12569/100000)⟩, ⟨areaIndex (2,5,9),true,(52731/500000)⟩,
   ⟨areaIndex (3,8,9),false,(45301/100000)⟩, ⟨areaIndex (3,7,9),false,(45301/100000)⟩, ⟨areaIndex (2,3,8),false,(246867/500000)⟩,
   ⟨areaIndex (0,5,8),false,(508189/1000000)⟩, ⟨areaIndex (0,4,8),false,(4769/10000)⟩, ⟨areaIndex (3,7,8),false,(5629/25000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[60, 35, 1, 36, 25],⟨areaIndex (3,8,9),true,(245543/1000000)⟩⟩, .regular ⟨.polynomial 13,[58, 36, 52, 47, 16],⟨areaIndex (1,3,9),true,(134243/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[69, 49, 64, 57, 21],⟨areaIndex (0,2,5),true,(26073/200000)⟩⟩, .regular ⟨.polynomial 15,[12, 18, 0, 39, 65],⟨areaIndex (2,5,8),false,(85831/125000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 39, 66, 9, 19],⟨areaIndex (0,5,9),true,(34041/200000)⟩⟩, .regular ⟨.polynomial 17,[60, 40, 56, 10, 20],⟨areaIndex (1,5,9),true,(143237/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[67, 47, 64, 9, 17],⟨areaIndex (0,2,7),true,(102693/1000000)⟩⟩, .regular ⟨.polynomial 19,[11, 48, 56, 10, 18],⟨areaIndex (1,2,7),true,(23239/200000)⟩⟩,
   .regular ⟨.polynomial 20,[47, 37, 45, 39, 15],⟨areaIndex (4,5,7),true,(114553/1000000)⟩⟩, .regular ⟨.polynomial 21,[62, 44, 3, 55, 27],⟨areaIndex (2,5,9),true,(55299/500000)⟩⟩,
   .regular ⟨.polynomial 22,[56, 40, 52, 9, 23],⟨areaIndex (2,8,9),true,(4447/40000)⟩⟩, .regular ⟨.polynomial 23,[56, 71, 44, 76, 54, 73, 37],⟨areaIndex (2,5,8),true,(289349/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(289349/1000000)⟩, ⟨areaIndex (2,8,9),true,(4447/40000)⟩, ⟨areaIndex (2,5,9),true,(55299/500000)⟩,
   ⟨areaIndex (4,5,7),true,(114553/1000000)⟩, ⟨areaIndex (1,2,7),true,(23239/200000)⟩, ⟨areaIndex (0,2,7),true,(102693/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(143237/1000000)⟩, ⟨areaIndex (0,5,9),true,(34041/200000)⟩, ⟨areaIndex (2,5,8),false,(85831/125000)⟩,
   ⟨areaIndex (0,2,5),true,(26073/200000)⟩, ⟨areaIndex (1,3,9),true,(134243/1000000)⟩, ⟨areaIndex (3,8,9),true,(245543/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[60, 70, 12, 5, 55, 73, 20],⟨areaIndex (0,4,7),true,(204657/1000000)⟩⟩, .regular ⟨.polynomial 25,[78, 63, 61, 80, 76, 68, 32],⟨areaIndex (0,2,4),true,(9763/62500)⟩⟩,
   .regular ⟨.polynomial 26,[62, 63, 14, 6, 57, 18, 22],⟨areaIndex (1,4,7),true,(225941/1000000)⟩⟩, .regular ⟨.polynomial 27,[62, 64, 51, 7, 3, 19, 23],⟨areaIndex (1,5,7),true,(56567/250000)⟩⟩,
   .regular ⟨.polynomial 28,[51, 8, 6, 20, 62, 0, 31],⟨areaIndex (1,7,9),true,(120203/1000000)⟩⟩, .regular ⟨.polynomial 29,[53, 0, 45, 21, 52, 66, 23],⟨areaIndex (1,5,7),true,(3057/12500)⟩⟩,
   .regular ⟨.polynomial 30,[80, 61, 54, 4, 78, 63, 34],⟨areaIndex (0,5,8),true,(137243/500000)⟩⟩, .regular ⟨.polynomial 31,[88, 63, 82, 11, 87, 22, 39],⟨areaIndex (0,2,7),true,(15533/125000)⟩⟩,
   .regular ⟨.polynomial 32,[83, 61, 20, 0, 80, 64, 30],⟨areaIndex (2,3,7),true,(216531/1000000)⟩⟩, .regular ⟨.polynomial 33,[90, 64, 84, 75, 89, 23, 41],⟨areaIndex (0,2,8),true,(7343/25000)⟩⟩,
   .regular ⟨.polynomial 34,[59, 11, 51, 24, 57, 63, 18],⟨areaIndex (3,7,9),true,(86827/500000)⟩⟩, .regular ⟨.polynomial 35,[9, 59, 66, 85, 1, 63, 38],⟨areaIndex (0,4,8),true,(3061/12500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(3061/12500)⟩, ⟨areaIndex (3,7,9),true,(86827/500000)⟩, ⟨areaIndex (0,2,8),true,(7343/25000)⟩,
   ⟨areaIndex (2,3,7),true,(216531/1000000)⟩, ⟨areaIndex (0,2,7),true,(15533/125000)⟩, ⟨areaIndex (0,5,8),true,(137243/500000)⟩,
   ⟨areaIndex (1,5,7),true,(3057/12500)⟩, ⟨areaIndex (1,7,9),true,(120203/1000000)⟩, ⟨areaIndex (1,5,7),true,(56567/250000)⟩,
   ⟨areaIndex (1,4,7),true,(225941/1000000)⟩, ⟨areaIndex (0,2,4),true,(9763/62500)⟩, ⟨areaIndex (0,4,7),true,(204657/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[80, 60, 67, 75, 78, 64, 39],⟨areaIndex (1,4,8),true,(7417/31250)⟩⟩, .regular ⟨.polynomial 37,[94, 57, 88, 74, 93, 59, 45],⟨areaIndex (0,7,8),true,(49433/500000)⟩⟩,
   .regular ⟨.polynomial 38,[66, 0, 85, 60, 88, 58, 52],⟨areaIndex (5,7,8),true,(97049/1000000)⟩⟩, .regular ⟨.polynomial 39,[96, 56, 89, 10, 94, 4, 46],⟨areaIndex (0,7,9),true,(459/4000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 2, 69],⟨areaIndex (0,2,8),true,(31613/100000)⟩⟩, .regular ⟨.polynomial 41,[90, 3, 63],⟨areaIndex (0,3,8),true,(142433/500000)⟩⟩,
   .regular ⟨.polynomial 42,[17, 2, 61],⟨areaIndex (0,4,9),true,(412407/1000000)⟩⟩, .regular ⟨.polynomial 43,[23, 80, 72],⟨areaIndex (1,2,8),true,(60439/200000)⟩⟩,
   .regular ⟨.polynomial 44,[52, 7, 32],⟨areaIndex (1,3,8),false,(554191/1000000)⟩⟩, .regular ⟨.polynomial 45,[37, 82, 67],⟨areaIndex (1,3,8),true,(31169/100000)⟩⟩,
   .regular ⟨.polynomial 46,[19, 17, 65],⟨areaIndex (1,4,9),true,(54893/125000)⟩⟩, .regular ⟨.polynomial 47,[51, 37, 35],⟨areaIndex (2,4,8),false,(101661/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(101661/200000)⟩, ⟨areaIndex (1,4,9),true,(54893/125000)⟩, ⟨areaIndex (1,3,8),true,(31169/100000)⟩,
   ⟨areaIndex (1,3,8),false,(554191/1000000)⟩, ⟨areaIndex (1,2,8),true,(60439/200000)⟩, ⟨areaIndex (0,4,9),true,(412407/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(142433/500000)⟩, ⟨areaIndex (0,2,8),true,(31613/100000)⟩, ⟨areaIndex (0,7,9),true,(459/4000)⟩,
   ⟨areaIndex (5,7,8),true,(97049/1000000)⟩, ⟨areaIndex (0,7,8),true,(49433/500000)⟩, ⟨areaIndex (1,4,8),true,(7417/31250)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 48,[36, 70, 68],⟨areaIndex (3,4,7),true,(144403/500000)⟩⟩, .regular ⟨.polynomial 49,[73, 71, 10],⟨areaIndex (3,5,7),true,(283049/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[29, 69, 67],⟨areaIndex (4,5,9),true,(300553/1000000)⟩⟩, .regular ⟨.polynomial 51,[12, 68, 66],⟨areaIndex (5,8,9),true,(283049/1000000)⟩⟩,
   .support 52 ⟨areaIndex (1,2,8), areaIndex (2,4,8), areaIndex (1,2,4), (1023/1000)⟩ [8, 4] ⟨areaIndex (1,2,4),true,(152041/1000000)⟩, .support 53 ⟨areaIndex (0,2,8), areaIndex (2,4,8), areaIndex (0,2,4), (1023/1000)⟩ [12, 5] ⟨areaIndex (0,2,4),true,(39763/250000)⟩,
   .support 54 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [10, 9] ⟨areaIndex (1,2,3),true,(69243/500000)⟩, .regular ⟨.polynomial 55,[0],⟨areaIndex (1,2,5),true,(69243/500000)⟩⟩,
   .regular ⟨.polynomial 56,[84],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 56,[92],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 57,[94],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,4, false⟩,[73, 10, 34, 108, 73],⟨areaIndex (0,4,7),false,(233547/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(233547/500000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(69243/500000)⟩, ⟨areaIndex (1,2,3),true,(69243/500000)⟩,
   ⟨areaIndex (0,2,4),true,(39763/250000)⟩, ⟨areaIndex (1,2,4),true,(152041/1000000)⟩, ⟨areaIndex (5,8,9),true,(283049/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(300553/1000000)⟩, ⟨areaIndex (3,5,7),true,(283049/1000000)⟩, ⟨areaIndex (3,4,7),true,(144403/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[74, 11, 35, 109, 117, 100],⟨areaIndex (1,3,7),true,(31859/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[75, 12, 36, 110, 115, 47, 14],⟨areaIndex (1,7,9),true,(2201/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[76, 50, 26, 20, 115, 98],⟨areaIndex (2,3,8),true,(32777/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[76, 87, 32, 21, 77, 110],⟨areaIndex (0,4,8),false,(14199/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[77, 88, 33, 22, 10, 68, 97],⟨areaIndex (2,4,8),false,(443073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[78, 89, 34, 23, 50, 8],⟨areaIndex (2,5,8),false,(10077/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[79, 90, 35, 24, 117, 94],⟨areaIndex (3,4,8),true,(51713/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[80, 91, 36, 25, 56, 90],⟨areaIndex (3,8,9),true,(31271/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,4,9, true⟩,[81, 92, 37, 26, 25, 69, 17],⟨areaIndex (4,8,9),false,(12761/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,5,9, true⟩,[82, 93, 38, 27, 52, 69],⟨areaIndex (5,8,9),false,(452849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[78, 21, 43, 9, 125, 120, 117],⟨areaIndex (0,5,7),true,(244833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[79, 22, 44, 10, 112, 105, 101],⟨areaIndex (2,7,9),true,(119503/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(119503/1000000)⟩, ⟨areaIndex (0,5,7),true,(244833/1000000)⟩, ⟨areaIndex (5,8,9),false,(452849/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(12761/50000)⟩, ⟨areaIndex (3,8,9),true,(31271/125000)⟩, ⟨areaIndex (3,4,8),true,(51713/500000)⟩,
   ⟨areaIndex (2,5,8),false,(10077/20000)⟩, ⟨areaIndex (2,4,8),false,(443073/1000000)⟩, ⟨areaIndex (0,4,8),false,(14199/31250)⟩,
   ⟨areaIndex (2,3,8),true,(32777/125000)⟩, ⟨areaIndex (1,7,9),true,(2201/15625)⟩, ⟨areaIndex (1,3,7),true,(31859/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[80, 5, 35, 26, 80],⟨areaIndex (1,3,8),false,(553571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,9, true⟩,[81, 6, 36, 27, 79, 78],⟨areaIndex (1,8,9),false,(370203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[82, 7, 37, 28, 115, 108, 104],⟨areaIndex (2,8,9),true,(157823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[2, 97, 112, 14, 131, 126, 39],⟨areaIndex (0,4,7),true,(4731/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,4,5, false⟩,[2, 91, 14, 113, 114, 97, 25],⟨areaIndex (4,5,7),true,(6033/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[81, 10, 108, 14, 135, 134, 133],⟨areaIndex (0,1,8),true,(57779/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[82, 11, 109, 15, 131, 92],⟨areaIndex (0,3,8),false,(444977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[83, 12, 110, 16, 64, 129, 126],⟨areaIndex (0,5,8),true,(72787/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[84, 13, 111, 17, 25, 88],⟨areaIndex (1,3,8),false,(241367/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[85, 14, 112, 18, 25, 120, 119],⟨areaIndex (1,5,8),true,(59837/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[86, 15, 113, 19, 123, 88, 87],⟨areaIndex (1,8,9),false,(715051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[87, 16, 114, 20, 85, 84],⟨areaIndex (3,8,9),false,(442613/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(442613/1000000)⟩, ⟨areaIndex (1,8,9),false,(715051/1000000)⟩, ⟨areaIndex (1,5,8),true,(59837/200000)⟩,
   ⟨areaIndex (1,3,8),false,(241367/500000)⟩, ⟨areaIndex (0,5,8),true,(72787/250000)⟩, ⟨areaIndex (0,3,8),false,(444977/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(57779/500000)⟩, ⟨areaIndex (4,5,7),true,(6033/50000)⟩, ⟨areaIndex (0,4,7),true,(4731/20000)⟩,
   ⟨areaIndex (2,8,9),true,(157823/1000000)⟩, ⟨areaIndex (1,8,9),false,(370203/500000)⟩, ⟨areaIndex (1,3,8),false,(553571/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[88, 17, 115, 21, 25, 26],⟨areaIndex (4,5,8),false,(106659/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[20, 105, 114, 117, 26, 0],⟨areaIndex (4,5,7),false,(111159/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[86, 34, 18, 110, 29, 120],⟨areaIndex (2,3,8),false,(60387/125000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[17, 102, 104, 48, 72, 46, 139],⟨areaIndex (0,2,7),true,(2289/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[18, 103, 105, 49, 32, 44, 129],⟨areaIndex (1,2,7),true,(72651/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,4,8, false⟩,[19, 104, 106, 50, 4, 20],⟨areaIndex (4,7,8),false,(97101/500000)⟩⟩,
   .regular ⟨.polynomial 58,[52, 110],⟨areaIndex (0,3,4),true,(174679/250000)⟩⟩, .regular ⟨.polynomial 59,[53, 52],⟨areaIndex (0,3,5),true,(140553/200000)⟩⟩,
   .regular ⟨.polynomial 60,[4, 54, 121],⟨areaIndex (0,2,8),true,(169181/500000)⟩⟩, .regular ⟨.polynomial 61,[4, 130, 122],⟨areaIndex (1,2,8),true,(165651/500000)⟩⟩,
   .regular ⟨.polynomial 62,[48, 12, 118],⟨areaIndex (1,3,5),true,(5631/8000)⟩⟩, .regular ⟨.polynomial 63,[34, 132, 117],⟨areaIndex (1,3,8),true,(78359/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(78359/250000)⟩, ⟨areaIndex (1,3,5),true,(5631/8000)⟩, ⟨areaIndex (1,2,8),true,(165651/500000)⟩,
   ⟨areaIndex (0,2,8),true,(169181/500000)⟩, ⟨areaIndex (0,3,5),true,(140553/200000)⟩, ⟨areaIndex (0,3,4),true,(174679/250000)⟩,
   ⟨areaIndex (4,7,8),false,(97101/500000)⟩, ⟨areaIndex (1,2,7),true,(72651/500000)⟩, ⟨areaIndex (0,2,7),true,(2289/15625)⟩,
   ⟨areaIndex (2,3,8),false,(60387/125000)⟩, ⟨areaIndex (4,5,7),false,(111159/500000)⟩, ⟨areaIndex (4,5,8),false,(106659/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 63,[15, 133, 118],⟨areaIndex (1,3,7),false,(148367/500000)⟩⟩, .regular ⟨.polynomial 64,[129, 25, 116],⟨areaIndex (2,4,9),true,(305503/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[31, 120, 118],⟨areaIndex (3,4,7),true,(144713/500000)⟩⟩, .regular ⟨.polynomial 66,[22, 118, 116],⟨areaIndex (4,5,9),true,(15333/50000)⟩⟩,
   .regular ⟨.polynomial 6,[44, 134, 141, 135, 110],⟨areaIndex (2,5,9),true,(111557/1000000)⟩⟩, .regular ⟨.polynomial 7,[158, 2, 150, 141, 115],⟨areaIndex (1,3,7),true,(63773/500000)⟩⟩,
   .regular ⟨.polynomial 9,[155, 35, 60, 138, 116],⟨areaIndex (2,3,8),true,(262393/1000000)⟩⟩, .regular ⟨.polynomial 10,[156, 126, 11, 137, 46],⟨areaIndex (0,3,9),true,(128687/500000)⟩⟩,
   .regular ⟨.polynomial 11,[13, 128, 62, 132, 117],⟨areaIndex (3,4,8),true,(25981/250000)⟩⟩, .regular ⟨.polynomial 67,[161, 141, 14, 52, 113],⟨areaIndex (0,2,4),true,(100387/500000)⟩⟩,
   .regular ⟨.polynomial 68,[120, 47, 0, 134, 142],⟨areaIndex (0,4,5),false,(173697/500000)⟩⟩, .regular ⟨.polynomial 17,[51, 130, 12, 6, 50],⟨areaIndex (1,5,9),true,(192537/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(192537/1000000)⟩, ⟨areaIndex (0,4,5),false,(173697/500000)⟩, ⟨areaIndex (0,2,4),true,(100387/500000)⟩,
   ⟨areaIndex (3,4,8),true,(25981/250000)⟩, ⟨areaIndex (0,3,9),true,(128687/500000)⟩, ⟨areaIndex (2,3,8),true,(262393/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(63773/500000)⟩, ⟨areaIndex (2,5,9),true,(111557/1000000)⟩, ⟨areaIndex (4,5,9),true,(15333/50000)⟩,
   ⟨areaIndex (3,4,7),true,(144713/500000)⟩, ⟨areaIndex (2,4,9),true,(305503/1000000)⟩, ⟨areaIndex (1,3,7),false,(148367/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 69,[48, 11, 157, 81, 9],⟨areaIndex (0,1,7),false,(25393/62500)⟩⟩, .regular ⟨.polynomial 70,[33, 126, 38, 128, 23],⟨areaIndex (0,7,9),true,(201371/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[83, 139, 147, 142, 20],⟨areaIndex (1,2,7),true,(30547/200000)⟩⟩, .regular ⟨.polynomial 72,[84, 128, 81, 130, 25],⟨areaIndex (1,7,9),true,(196819/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[18, 7, 16, 143, 25],⟨areaIndex (1,4,8),true,(252287/1000000)⟩⟩, .regular ⟨.polynomial 21,[154, 136, 5, 147, 119],⟨areaIndex (2,5,9),true,(117111/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[150, 151, 9, 3, 145, 12, 27],⟨areaIndex (1,4,7),true,(120059/500000)⟩⟩, .regular ⟨.polynomial 29,[139, 3, 63, 13, 138, 152, 31],⟨areaIndex (1,5,7),true,(13437/50000)⟩⟩,
   .regular ⟨.polynomial 74,[169, 153, 83, 38, 165, 22, 35],⟨areaIndex (0,2,7),true,(81159/500000)⟩⟩, .regular ⟨.polynomial 75,[26, 154, 18, 39, 166, 4, 36],⟨areaIndex (0,4,7),true,(15781/62500)⟩⟩,
   .regular ⟨.polynomial 76,[26, 155, 68, 40, 167, 36, 37],⟨areaIndex (0,5,7),true,(52157/200000)⟩⟩, .regular ⟨.polynomial 32,[28, 148, 14, 2, 77, 151, 55],⟨areaIndex (2,3,7),true,(47689/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(47689/200000)⟩, ⟨areaIndex (0,5,7),true,(52157/200000)⟩, ⟨areaIndex (0,4,7),true,(15781/62500)⟩,
   ⟨areaIndex (0,2,7),true,(81159/500000)⟩, ⟨areaIndex (1,5,7),true,(13437/50000)⟩, ⟨areaIndex (1,4,7),true,(120059/500000)⟩,
   ⟨areaIndex (2,5,9),true,(117111/1000000)⟩, ⟨areaIndex (1,4,8),true,(252287/1000000)⟩, ⟨areaIndex (1,7,9),true,(196819/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(30547/200000)⟩, ⟨areaIndex (0,7,9),true,(201371/1000000)⟩, ⟨areaIndex (0,1,7),false,(25393/62500)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 34,[70, 45, 137, 17, 143, 149, 54],⟨areaIndex (3,7,9),true,(26519/100000)⟩⟩, .regular ⟨.polynomial 35,[15, 145, 152, 29, 28, 149, 64],⟨areaIndex (0,4,8),true,(8483/31250)⟩⟩,
   .regular ⟨.polynomial 36,[69, 146, 153, 27, 28, 150, 65],⟨areaIndex (1,4,8),true,(266077/1000000)⟩⟩, .regular ⟨.polynomial 77,[181, 24, 70, 172, 179, 3, 26],⟨areaIndex (0,2,4),true,(6977/31250)⟩⟩,
   .regular ⟨.polynomial 78,[182, 74, 68, 173, 179, 4, 27],⟨areaIndex (0,2,5),true,(41369/200000)⟩⟩, .regular ⟨.polynomial 79,[180, 4, 17, 174, 179, 75, 28],⟨areaIndex (0,5,9),true,(29021/125000)⟩⟩,
   .regular ⟨.polynomial 37,[183, 146, 35, 163, 182, 148, 134],⟨areaIndex (0,7,8),true,(99357/1000000)⟩⟩, .regular ⟨.polynomial 38,[155, 0, 174, 149, 35, 147, 141],⟨areaIndex (5,7,8),true,(98063/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[151, 157, 14, 150, 162, 0, 71],⟨areaIndex (7,8,9),true,(46611/500000)⟩⟩, .regular ⟨.polynomial 81,[20, 178, 32],⟨areaIndex (0,1,3),false,(305011/500000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 3, 159],⟨areaIndex (0,2,8),true,(14187/40000)⟩⟩, .regular ⟨.polynomial 41,[180, 4, 153],⟨areaIndex (0,3,8),true,(285357/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(285357/1000000)⟩, ⟨areaIndex (0,2,8),true,(14187/40000)⟩, ⟨areaIndex (0,1,3),false,(305011/500000)⟩,
   ⟨areaIndex (7,8,9),true,(46611/500000)⟩, ⟨areaIndex (5,7,8),true,(98063/1000000)⟩, ⟨areaIndex (0,7,8),true,(99357/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(29021/125000)⟩, ⟨areaIndex (0,2,5),true,(41369/200000)⟩, ⟨areaIndex (0,2,4),true,(6977/31250)⟩,
   ⟨areaIndex (1,4,8),true,(266077/1000000)⟩, ⟨areaIndex (0,4,8),true,(8483/31250)⟩, ⟨areaIndex (3,7,9),true,(26519/100000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 42,[14, 22, 151],⟨areaIndex (0,4,9),true,(546867/1000000)⟩⟩, .regular ⟨.polynomial 43,[22, 170, 162],⟨areaIndex (1,2,8),true,(67747/200000)⟩⟩,
   .regular ⟨.polynomial 82,[38, 52, 158],⟨areaIndex (1,3,5),true,(705621/1000000)⟩⟩, .regular ⟨.polynomial 45,[33, 172, 157],⟨areaIndex (1,3,8),true,(156773/500000)⟩⟩,
   .regular ⟨.polynomial 48,[31, 158, 156],⟨areaIndex (3,4,7),true,(72481/250000)⟩⟩, .regular ⟨.polynomial 49,[161, 159, 9],⟨areaIndex (3,5,7),true,(284063/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[53, 156, 68],⟨areaIndex (4,5,9),false,(573167/1000000)⟩⟩, .regular ⟨.polynomial 51,[11, 156, 10],⟨areaIndex (5,8,9),true,(56857/200000)⟩⟩,
   .support 52 ⟨areaIndex (1,2,8), areaIndex (2,4,8), areaIndex (1,2,4), (1023/1000)⟩ [6, 75] ⟨areaIndex (1,2,4),true,(24003/125000)⟩, .support 84 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [43, 2] ⟨areaIndex (2,5,9),true,(26867/200000)⟩,
   .support 54 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [8, 61] ⟨areaIndex (1,2,3),true,(44723/250000)⟩, .regular ⟨.polynomial 55,[0],⟨areaIndex (1,2,5),true,(44723/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(44723/250000)⟩, ⟨areaIndex (1,2,3),true,(44723/250000)⟩, ⟨areaIndex (2,5,9),true,(26867/200000)⟩,
   ⟨areaIndex (1,2,4),true,(24003/125000)⟩, ⟨areaIndex (5,8,9),true,(56857/200000)⟩, ⟨areaIndex (4,5,9),false,(573167/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(284063/1000000)⟩, ⟨areaIndex (3,4,7),true,(72481/250000)⟩, ⟨areaIndex (1,3,8),true,(156773/500000)⟩,
   ⟨areaIndex (1,3,5),true,(705621/1000000)⟩, ⟨areaIndex (1,2,8),true,(67747/200000)⟩, ⟨areaIndex (0,4,9),true,(546867/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 85,[37],⟨areaIndex (0,1,5),false,(173697/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[159, 8, 27, 194, 202, 185],⟨areaIndex (1,3,7),true,(25527/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,1, true⟩,[159, 8, 27, 195, 16, 1],⟨areaIndex (0,1,7),false,(385401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[160, 171, 67, 15, 161, 194],⟨areaIndex (0,4,8),false,(453843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[161, 172, 68, 16, 204, 156, 186],⟨areaIndex (1,4,8),false,(464483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[162, 173, 69, 17, 25, 153, 182],⟨areaIndex (2,4,8),false,(217873/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[163, 174, 70, 18, 59, 178],⟨areaIndex (3,4,8),true,(12997/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[164, 175, 71, 19, 47, 174],⟨areaIndex (3,8,9),true,(63047/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,4,9, true⟩,[165, 176, 72, 20, 19, 153, 52],⟨areaIndex (4,8,9),false,(119239/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,5,9, true⟩,[166, 177, 73, 21, 27, 153],⟨areaIndex (5,8,9),false,(222921/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[75, 176, 27, 203, 212, 11, 20],⟨areaIndex (1,2,7),true,(10221/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[163, 18, 40, 9, 196, 189, 57],⟨areaIndex (2,7,9),true,(123327/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(123327/1000000)⟩, ⟨areaIndex (1,2,7),true,(10221/62500)⟩, ⟨areaIndex (5,8,9),false,(222921/500000)⟩,
   ⟨areaIndex (4,8,9),false,(119239/500000)⟩, ⟨areaIndex (3,8,9),true,(63047/250000)⟩, ⟨areaIndex (3,4,8),true,(12997/125000)⟩,
   ⟨areaIndex (2,4,8),false,(217873/500000)⟩, ⟨areaIndex (1,4,8),false,(464483/1000000)⟩, ⟨areaIndex (0,4,8),false,(453843/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(385401/1000000)⟩, ⟨areaIndex (1,3,7),true,(25527/200000)⟩, ⟨areaIndex (0,1,5),false,(173697/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[164, 5, 33, 20, 13, 192],⟨areaIndex (2,3,8),true,(132053/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[76, 179, 194, 11, 213, 66, 35],⟨areaIndex (0,4,7),true,(263749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[77, 180, 195, 12, 213, 66, 78],⟨areaIndex (0,5,7),true,(262863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,5, false⟩,[76, 30, 47, 196, 197, 180, 59],⟨areaIndex (4,5,7),true,(122439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[164, 9, 191, 3, 218, 217, 216],⟨areaIndex (0,1,8),true,(23117/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[165, 10, 192, 4, 36, 69, 208],⟨areaIndex (0,5,8),true,(303181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[166, 11, 193, 5, 214, 174, 173],⟨areaIndex (0,8,9),false,(91667/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[167, 12, 194, 6, 20, 171],⟨areaIndex (1,3,8),false,(19089/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[168, 13, 195, 7, 20, 29, 202],⟨areaIndex (1,5,8),true,(76951/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[169, 14, 196, 8, 206, 171, 170],⟨areaIndex (1,8,9),false,(714423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[170, 15, 197, 9, 168, 167],⟨areaIndex (3,8,9),false,(221233/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[171, 16, 198, 10, 108, 109],⟨areaIndex (4,5,8),false,(4253/20000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(4253/20000)⟩, ⟨areaIndex (3,8,9),false,(221233/500000)⟩, ⟨areaIndex (1,8,9),false,(714423/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(76951/250000)⟩, ⟨areaIndex (1,3,8),false,(19089/40000)⟩, ⟨areaIndex (0,8,9),false,(91667/125000)⟩,
   ⟨areaIndex (0,5,8),true,(303181/1000000)⟩, ⟨areaIndex (0,1,8),true,(23117/200000)⟩, ⟨areaIndex (4,5,7),true,(122439/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(262863/1000000)⟩, ⟨areaIndex (0,4,7),true,(263749/1000000)⟩, ⟨areaIndex (2,3,8),true,(132053/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[18, 188, 197, 200, 109, 0],⟨areaIndex (4,5,7),false,(6899/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[169, 29, 17, 193, 112, 203],⟨areaIndex (2,3,8),false,(481737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[16, 41, 187, 42, 45, 39, 222],⟨areaIndex (0,2,7),true,(171387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,4,8, false⟩,[17, 42, 188, 43, 3, 18],⟨areaIndex (4,7,8),false,(183333/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[45, 192],⟨areaIndex (0,3,4),true,(699207/1000000)⟩⟩, .regular ⟨.polynomial 59,[46, 45],⟨areaIndex (0,3,5),true,(70427/100000)⟩⟩,
   .regular ⟨.polynomial 60,[3, 47, 203],⟨areaIndex (0,2,8),true,(11367/31250)⟩⟩, .regular ⟨.polynomial 61,[20, 212, 204],⟨areaIndex (1,2,8),true,(10923/31250)⟩⟩,
   .regular ⟨.polynomial 63,[30, 213, 198],⟨areaIndex (1,3,8),true,(62727/200000)⟩⟩, .regular ⟨.polynomial 63,[13, 214, 199],⟨areaIndex (1,3,7),false,(11649/40000)⟩⟩,
   .regular ⟨.polynomial 64,[210, 22, 197],⟨areaIndex (2,4,9),true,(309327/1000000)⟩⟩, .regular ⟨.polynomial 65,[28, 201, 199],⟨areaIndex (3,4,7),true,(36247/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(36247/125000)⟩, ⟨areaIndex (2,4,9),true,(309327/1000000)⟩, ⟨areaIndex (1,3,7),false,(11649/40000)⟩,
   ⟨areaIndex (1,3,8),true,(62727/200000)⟩, ⟨areaIndex (1,2,8),true,(10923/31250)⟩, ⟨areaIndex (0,2,8),true,(11367/31250)⟩,
   ⟨areaIndex (0,3,5),true,(70427/100000)⟩, ⟨areaIndex (0,3,4),true,(699207/1000000)⟩, ⟨areaIndex (4,7,8),false,(183333/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(171387/1000000)⟩, ⟨areaIndex (2,3,8),false,(481737/1000000)⟩, ⟨areaIndex (4,5,7),false,(6899/31250)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 66,[20, 199, 197],⟨areaIndex (4,5,9),true,(308439/1000000)⟩⟩, .regular ⟨.polynomial 86,[238, 217, 8, 38, 189],⟨areaIndex (0,2,3),true,(32139/125000)⟩⟩,
   .regular ⟨.polynomial 7,[239, 2, 231, 222, 196],⟨areaIndex (1,3,7),true,(31911/250000)⟩⟩, .regular ⟨.polynomial 10,[1, 206, 9, 217, 126],⟨areaIndex (0,3,9),true,(16809/62500)⟩⟩,
   .regular ⟨.polynomial 11,[11, 208, 52, 212, 197],⟨areaIndex (3,4,8),true,(26007/250000)⟩⟩, .regular ⟨.polynomial 67,[241, 221, 12, 44, 193],⟨areaIndex (0,2,4),true,(232117/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[200, 127, 0, 214, 222],⟨areaIndex (0,4,5),false,(171597/500000)⟩⟩, .regular ⟨.polynomial 87,[1, 6, 234, 8, 198],⟨areaIndex (2,4,5),true,(57011/500000)⟩⟩,
   .regular ⟨.polynomial 16,[63, 211, 14, 46, 131],⟨areaIndex (0,5,9),true,(131289/500000)⟩⟩, .regular ⟨.polynomial 88,[31, 218, 62, 221, 17],⟨areaIndex (0,2,7),true,(92097/500000)⟩⟩,
   .regular ⟨.polynomial 70,[32, 207, 31, 209, 21],⟨areaIndex (0,7,9),true,(110919/500000)⟩⟩, .regular ⟨.polynomial 71,[76, 220, 228, 223, 19],⟨areaIndex (1,2,7),true,(168981/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(168981/1000000)⟩, ⟨areaIndex (0,7,9),true,(110919/500000)⟩, ⟨areaIndex (0,2,7),true,(92097/500000)⟩,
   ⟨areaIndex (0,5,9),true,(131289/500000)⟩, ⟨areaIndex (2,4,5),true,(57011/500000)⟩, ⟨areaIndex (0,4,5),false,(171597/500000)⟩,
   ⟨areaIndex (0,2,4),true,(232117/1000000)⟩, ⟨areaIndex (3,4,8),true,(26007/250000)⟩, ⟨areaIndex (0,3,9),true,(16809/62500)⟩,
   ⟨areaIndex (1,3,7),true,(31911/250000)⟩, ⟨areaIndex (0,2,3),true,(32139/125000)⟩, ⟨areaIndex (4,5,9),true,(308439/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 72,[77, 209, 76, 211, 23],⟨areaIndex (1,7,9),true,(214359/1000000)⟩⟩, .regular ⟨.polynomial 73,[17, 8, 16, 224, 44],⟨areaIndex (2,3,8),true,(133337/500000)⟩⟩,
   .regular ⟨.polynomial 26,[230, 231, 9, 2, 225, 11, 24],⟨areaIndex (1,4,7),true,(244393/1000000)⟩⟩, .regular ⟨.polynomial 29,[219, 2, 55, 12, 218, 232, 28],⟨areaIndex (1,5,7),true,(54587/200000)⟩⟩,
   .regular ⟨.polynomial 76,[22, 233, 58, 35, 245, 31, 32],⟨areaIndex (0,5,7),true,(26603/100000)⟩⟩, .regular ⟨.polynomial 32,[24, 226, 12, 7, 65, 229, 49],⟨areaIndex (2,3,7),true,(243973/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[12, 222, 229, 24, 23, 226, 141],⟨areaIndex (0,4,8),true,(55547/200000)⟩⟩, .regular ⟨.polynomial 77,[257, 19, 58, 248, 255, 1, 21],⟨areaIndex (0,2,4),true,(242437/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[258, 62, 56, 249, 255, 2, 22],⟨areaIndex (0,2,5),true,(903/4000)⟩⟩, .regular ⟨.polynomial 37,[258, 221, 28, 238, 257, 223, 209],⟨areaIndex (0,7,8),true,(6213/62500)⟩⟩,
   .regular ⟨.polynomial 38,[230, 0, 249, 224, 28, 222, 216],⟨areaIndex (5,7,8),true,(49117/500000)⟩⟩, .regular ⟨.polynomial 80,[226, 232, 61, 225, 237, 0, 146],⟨areaIndex (7,8,9),true,(47503/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(47503/500000)⟩, ⟨areaIndex (5,7,8),true,(49117/500000)⟩, ⟨areaIndex (0,7,8),true,(6213/62500)⟩,
   ⟨areaIndex (0,2,5),true,(903/4000)⟩, ⟨areaIndex (0,2,4),true,(242437/1000000)⟩, ⟨areaIndex (0,4,8),true,(55547/200000)⟩,
   ⟨areaIndex (2,3,7),true,(243973/1000000)⟩, ⟨areaIndex (0,5,7),true,(26603/100000)⟩, ⟨areaIndex (1,5,7),true,(54587/200000)⟩,
   ⟨areaIndex (1,4,7),true,(244393/1000000)⟩, ⟨areaIndex (2,3,8),true,(133337/500000)⟩, ⟨areaIndex (1,7,9),true,(214359/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 81,[57, 253, 26],⟨areaIndex (0,1,3),false,(291813/500000)⟩⟩, .regular ⟨.polynomial 40,[15, 3, 234],⟨areaIndex (0,2,8),true,(188301/500000)⟩⟩,
   .regular ⟨.polynomial 41,[255, 4, 228],⟨areaIndex (0,3,8),true,(8919/31250)⟩⟩, .regular ⟨.polynomial 42,[49, 16, 226],⟨areaIndex (0,4,9),true,(578587/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[16, 245, 237],⟨areaIndex (1,2,8),true,(354981/1000000)⟩⟩, .regular ⟨.polynomial 82,[32, 44, 233],⟨areaIndex (1,3,5),true,(714439/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[27, 247, 232],⟨areaIndex (1,3,8),true,(78411/250000)⟩⟩, .regular ⟨.polynomial 48,[26, 233, 231],⟨areaIndex (3,4,7),true,(72507/250000)⟩⟩,
   .regular ⟨.polynomial 49,[236, 234, 9],⟨areaIndex (3,5,7),true,(142117/500000)⟩⟩, .regular ⟨.polynomial 83,[45, 231, 59],⟨areaIndex (4,5,9),false,(141373/250000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 231, 10],⟨areaIndex (5,8,9),true,(1789/6250)⟩⟩, .support 52 ⟨areaIndex (1,2,8), areaIndex (2,4,8), areaIndex (1,2,4), (1023/1000)⟩ [6, 65] ⟨areaIndex (1,2,4),true,(203777/1000000)⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(203777/1000000)⟩, ⟨areaIndex (5,8,9),true,(1789/6250)⟩, ⟨areaIndex (4,5,9),false,(141373/250000)⟩,
   ⟨areaIndex (3,5,7),true,(142117/500000)⟩, ⟨areaIndex (3,4,7),true,(72507/250000)⟩, ⟨areaIndex (1,3,8),true,(78411/250000)⟩,
   ⟨areaIndex (1,3,5),true,(714439/1000000)⟩, ⟨areaIndex (1,2,8),true,(354981/1000000)⟩, ⟨areaIndex (0,4,9),true,(578587/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(8919/31250)⟩, ⟨areaIndex (0,2,8),true,(188301/500000)⟩, ⟨areaIndex (0,1,3),false,(291813/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.support 84 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [37, 2] ⟨areaIndex (2,5,9),true,(138337/1000000)⟩, .support 54 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [8, 53] ⟨areaIndex (1,2,3),true,(189383/1000000)⟩,
   .regular ⟨.polynomial 55,[0],⟨areaIndex (1,2,5),true,(189383/1000000)⟩⟩, .regular ⟨.polynomial 85,[32],⟨areaIndex (0,1,5),false,(171597/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[234, 8, 62, 269, 277, 260],⟨areaIndex (1,3,7),true,(127653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,1, true⟩,[234, 8, 24, 270, 16, 1],⟨areaIndex (0,1,7),false,(92439/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[235, 246, 60, 15, 236, 269],⟨areaIndex (0,4,8),false,(113447/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[236, 247, 61, 16, 236],⟨areaIndex (0,5,8),false,(501781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[237, 248, 62, 17, 280, 232, 262],⟨areaIndex (1,4,8),false,(18577/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[238, 249, 63, 18, 25, 229, 37],⟨areaIndex (2,4,8),false,(430953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[239, 250, 64, 19, 53, 254],⟨areaIndex (3,4,8),true,(104033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[240, 251, 65, 20, 43, 250],⟨areaIndex (3,8,9),true,(253451/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(253451/1000000)⟩, ⟨areaIndex (3,4,8),true,(104033/1000000)⟩, ⟨areaIndex (2,4,8),false,(430953/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(18577/40000)⟩, ⟨areaIndex (0,5,8),false,(501781/1000000)⟩, ⟨areaIndex (0,4,8),false,(113447/250000)⟩,
   ⟨areaIndex (0,1,7),false,(92439/250000)⟩, ⟨areaIndex (1,3,7),true,(127653/1000000)⟩, ⟨areaIndex (0,1,5),false,(171597/500000)⟩,
   ⟨areaIndex (1,2,5),true,(189383/1000000)⟩, ⟨areaIndex (1,2,3),true,(189383/1000000)⟩, ⟨areaIndex (2,5,9),true,(138337/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,4,9, true⟩,[241, 252, 66, 21, 20, 229, 47],⟨areaIndex (4,8,9),false,(58623/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,5,9, true⟩,[242, 253, 67, 22, 40, 229],⟨areaIndex (5,8,9),false,(442581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[67, 26, 39, 28, 288, 21, 271],⟨areaIndex (1,2,7),true,(689/4000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[239, 19, 36, 10, 272, 265, 52],⟨areaIndex (2,7,9),true,(123877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[68, 254, 269, 11, 288, 59, 33],⟨areaIndex (0,4,7),true,(66839/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[69, 255, 270, 12, 288, 59, 71],⟨areaIndex (0,5,7),true,(268343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,4,5, false⟩,[68, 30, 41, 271, 272, 255, 53],⟨areaIndex (4,5,7),true,(15341/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[239, 8, 266, 41, 34, 61, 282],⟨areaIndex (0,5,8),true,(152973/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[240, 9, 267, 42, 288, 248, 247],⟨areaIndex (0,8,9),false,(91659/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[241, 10, 268, 43, 19, 245],⟨areaIndex (1,3,8),false,(237947/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[242, 11, 269, 44, 19, 28, 276],⟨areaIndex (1,5,8),true,(311911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[243, 12, 270, 45, 280, 245, 244],⟨areaIndex (1,8,9),false,(357179/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(357179/500000)⟩, ⟨areaIndex (1,5,8),true,(311911/1000000)⟩, ⟨areaIndex (1,3,8),false,(237947/500000)⟩,
   ⟨areaIndex (0,8,9),false,(91659/125000)⟩, ⟨areaIndex (0,5,8),true,(152973/500000)⟩, ⟨areaIndex (4,5,7),true,(15341/125000)⟩,
   ⟨areaIndex (0,5,7),true,(268343/1000000)⟩, ⟨areaIndex (0,4,7),true,(66839/250000)⟩, ⟨areaIndex (2,7,9),true,(123877/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(689/4000)⟩, ⟨areaIndex (5,8,9),false,(442581/1000000)⟩, ⟨areaIndex (4,8,9),false,(58623/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[244, 13, 271, 46, 242, 241],⟨areaIndex (3,8,9),false,(442451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[245, 14, 272, 47, 182, 183],⟨areaIndex (4,5,8),false,(211743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[16, 262, 271, 274, 183, 0],⟨areaIndex (4,5,7),false,(1757/8000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[243, 28, 15, 267, 186, 277],⟨areaIndex (2,3,8),false,(119897/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,4,8, false⟩,[14, 40, 261, 41, 2, 15],⟨areaIndex (4,7,8),false,(36067/200000)⟩⟩, .regular ⟨.polynomial 58,[43, 265],⟨areaIndex (0,3,4),true,(349629/500000)⟩⟩,
   .regular ⟨.polynomial 59,[44, 43],⟨areaIndex (0,3,5),true,(176123/250000)⟩⟩, .regular ⟨.polynomial 0,[269, 43],⟨areaIndex (3,5,9),true,(86857/125000)⟩⟩,
   .regular ⟨.polynomial 61,[17, 285, 277],⟨areaIndex (1,2,8),true,(1433/4000)⟩⟩, .regular ⟨.polynomial 62,[38, 10, 273],⟨areaIndex (1,3,5),true,(143711/200000)⟩⟩,
   .regular ⟨.polynomial 63,[29, 287, 272],⟨areaIndex (1,3,8),true,(313653/1000000)⟩⟩, .regular ⟨.polynomial 63,[13, 288, 273],⟨areaIndex (1,3,7),false,(144947/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(144947/500000)⟩, ⟨areaIndex (1,3,8),true,(313653/1000000)⟩, ⟨areaIndex (1,3,5),true,(143711/200000)⟩,
   ⟨areaIndex (1,2,8),true,(1433/4000)⟩, ⟨areaIndex (3,5,9),true,(86857/125000)⟩, ⟨areaIndex (0,3,5),true,(176123/250000)⟩,
   ⟨areaIndex (0,3,4),true,(349629/500000)⟩, ⟨areaIndex (4,7,8),false,(36067/200000)⟩, ⟨areaIndex (2,3,8),false,(119897/250000)⟩,
   ⟨areaIndex (4,5,7),false,(1757/8000)⟩, ⟨areaIndex (4,5,8),false,(211743/1000000)⟩, ⟨areaIndex (3,8,9),false,(442451/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 64,[284, 20, 271],⟨areaIndex (2,4,9),true,(309877/1000000)⟩⟩, .regular ⟨.polynomial 65,[26, 275, 273],⟨areaIndex (3,4,7),true,(290033/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[19, 273, 271],⟨areaIndex (4,5,9),true,(38591/125000)⟩⟩, .regular ⟨.polynomial 86,[312, 291, 9, 37, 263],⟨areaIndex (0,2,3),true,(66331/250000)⟩⟩,
   .regular ⟨.polynomial 7,[313, 2, 305, 296, 270],⟨areaIndex (1,3,7),true,(63827/500000)⟩⟩, .regular ⟨.polynomial 10,[1, 9, 10, 291, 200],⟨areaIndex (0,3,9),true,(275501/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[272, 199, 58, 286, 294],⟨areaIndex (0,4,5),false,(341811/1000000)⟩⟩, .regular ⟨.polynomial 87,[59, 4, 306, 6, 270],⟨areaIndex (2,4,5),true,(7361/62500)⟩⟩,
   .regular ⟨.polynomial 16,[59, 12, 13, 43, 203],⟨areaIndex (0,5,9),true,(140199/500000)⟩⟩, .regular ⟨.polynomial 88,[28, 290, 59, 293, 16],⟨areaIndex (0,2,7),true,(94571/500000)⟩⟩,
   .regular ⟨.polynomial 70,[29, 279, 28, 281, 19],⟨areaIndex (0,7,9),true,(226841/1000000)⟩⟩, .regular ⟨.polynomial 71,[68, 292, 300, 295, 18],⟨areaIndex (1,2,7),true,(34799/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(34799/200000)⟩, ⟨areaIndex (0,7,9),true,(226841/1000000)⟩, ⟨areaIndex (0,2,7),true,(94571/500000)⟩,
   ⟨areaIndex (0,5,9),true,(140199/500000)⟩, ⟨areaIndex (2,4,5),true,(7361/62500)⟩, ⟨areaIndex (0,4,5),false,(341811/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(275501/1000000)⟩, ⟨areaIndex (1,3,7),true,(63827/500000)⟩, ⟨areaIndex (0,2,3),true,(66331/250000)⟩,
   ⟨areaIndex (4,5,9),true,(38591/125000)⟩, ⟨areaIndex (3,4,7),true,(290033/1000000)⟩, ⟨areaIndex (2,4,9),true,(309877/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 72,[69, 281, 68, 283, 21],⟨areaIndex (1,7,9),true,(109531/500000)⟩⟩, .regular ⟨.polynomial 89,[58, 286, 66, 289, 41],⟨areaIndex (3,4,8),true,(26093/250000)⟩⟩,
   .regular ⟨.polynomial 73,[17, 0, 15, 297, 41],⟨areaIndex (2,3,8),true,(53787/200000)⟩⟩, .regular ⟨.polynomial 26,[303, 304, 1, 3, 298, 10, 23],⟨areaIndex (1,4,7),true,(123353/500000)⟩⟩,
   .regular ⟨.polynomial 29,[292, 3, 53, 11, 20, 305, 27],⟨areaIndex (1,5,7),true,(274683/1000000)⟩⟩, .regular ⟨.polynomial 32,[23, 298, 3, 7, 62, 301, 46],⟨areaIndex (2,3,7),true,(245301/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[70, 294, 301, 23, 64, 298, 213],⟨areaIndex (0,4,8),true,(14009/50000)⟩⟩, .regular ⟨.polynomial 36,[55, 295, 302, 21, 22, 299, 214],⟨areaIndex (1,4,8),true,(13933/50000)⟩⟩,
   .regular ⟨.polynomial 77,[330, 18, 56, 321, 328, 2, 20],⟨areaIndex (0,2,4),true,(247823/1000000)⟩⟩, .regular ⟨.polynomial 78,[331, 60, 54, 322, 328, 3, 21],⟨areaIndex (0,2,5),true,(230633/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[331, 294, 28, 311, 330, 296, 282],⟨areaIndex (0,7,8),true,(99413/1000000)⟩⟩, .regular ⟨.polynomial 38,[303, 0, 322, 297, 28, 295, 289],⟨areaIndex (5,7,8),true,(98259/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(98259/1000000)⟩, ⟨areaIndex (0,7,8),true,(99413/1000000)⟩, ⟨areaIndex (0,2,5),true,(230633/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(247823/1000000)⟩, ⟨areaIndex (1,4,8),true,(13933/50000)⟩, ⟨areaIndex (0,4,8),true,(14009/50000)⟩,
   ⟨areaIndex (2,3,7),true,(245301/1000000)⟩, ⟨areaIndex (1,5,7),true,(274683/1000000)⟩, ⟨areaIndex (1,4,7),true,(123353/500000)⟩,
   ⟨areaIndex (2,3,8),true,(53787/200000)⟩, ⟨areaIndex (3,4,8),true,(26093/250000)⟩, ⟨areaIndex (1,7,9),true,(109531/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 80,[28, 305, 59, 298, 310, 0, 219],⟨areaIndex (7,8,9),true,(95507/1000000)⟩⟩, .regular ⟨.polynomial 81,[55, 326, 25],⟨areaIndex (0,1,3),false,(11333/20000)⟩⟩,
   .regular ⟨.polynomial 40,[16, 3, 307],⟨areaIndex (0,2,8),true,(76311/200000)⟩⟩, .regular ⟨.polynomial 41,[328, 4, 301],⟨areaIndex (0,3,8),true,(285413/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[47, 17, 299],⟨areaIndex (0,4,9),true,(587197/1000000)⟩⟩, .regular ⟨.polynomial 90,[6, 18, 4],⟨areaIndex (0,8,9),true,(421761/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[18, 319, 311],⟨areaIndex (1,2,8),true,(71999/200000)⟩⟩, .regular ⟨.polynomial 44,[32, 11, 17],⟨areaIndex (1,3,4),true,(139337/200000)⟩⟩,
   .regular ⟨.polynomial 82,[33, 45, 308],⟨areaIndex (1,3,5),true,(179641/250000)⟩⟩, .regular ⟨.polynomial 45,[28, 322, 307],⟨areaIndex (1,3,8),true,(156827/500000)⟩⟩,
   .regular ⟨.polynomial 48,[20, 308, 306],⟨areaIndex (3,4,7),true,(72593/250000)⟩⟩, .regular ⟨.polynomial 49,[311, 309, 11],⟨areaIndex (3,5,7),true,(284259/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(284259/1000000)⟩, ⟨areaIndex (3,4,7),true,(72593/250000)⟩, ⟨areaIndex (1,3,8),true,(156827/500000)⟩,
   ⟨areaIndex (1,3,5),true,(179641/250000)⟩, ⟨areaIndex (1,3,4),true,(139337/200000)⟩, ⟨areaIndex (1,2,8),true,(71999/200000)⟩,
   ⟨areaIndex (0,8,9),true,(421761/1000000)⟩, ⟨areaIndex (0,4,9),true,(587197/1000000)⟩, ⟨areaIndex (0,3,8),true,(285413/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(76311/200000)⟩, ⟨areaIndex (0,1,3),false,(11333/20000)⟩, ⟨areaIndex (7,8,9),true,(95507/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 83,[46, 306, 58],⟨areaIndex (4,5,9),false,(140331/250000)⟩⟩, .regular ⟨.polynomial 51,[13, 306, 12],⟨areaIndex (5,8,9),true,(143383/500000)⟩⟩,
   .support 52 ⟨areaIndex (1,2,8), areaIndex (2,4,8), areaIndex (1,2,4), (1023/1000)⟩ [7, 64] ⟨areaIndex (1,2,4),true,(104171/500000)⟩, .support 84 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [38, 2] ⟨areaIndex (2,5,9),true,(69923/500000)⟩,
   .support 54 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [9, 54] ⟨areaIndex (1,2,3),true,(192527/1000000)⟩, .regular ⟨.polynomial 55,[0],⟨areaIndex (1,2,5),true,(192527/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[35],⟨areaIndex (0,1,5),false,(341811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[309, 8, 62, 344, 352, 11],⟨areaIndex (1,3,7),true,(128009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,1, true⟩,[309, 8, 62, 345, 18, 1],⟨areaIndex (0,1,7),false,(359893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[310, 321, 61, 17, 311, 344],⟨areaIndex (0,4,8),false,(453783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[311, 322, 62, 18, 311],⟨areaIndex (0,5,8),false,(31361/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[312, 323, 63, 19, 355, 307, 337],⟨areaIndex (1,4,8),false,(464419/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(464419/1000000)⟩, ⟨areaIndex (0,5,8),false,(31361/62500)⟩, ⟨areaIndex (0,4,8),false,(453783/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(359893/1000000)⟩, ⟨areaIndex (1,3,7),true,(128009/1000000)⟩, ⟨areaIndex (0,1,5),false,(341811/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(192527/1000000)⟩, ⟨areaIndex (1,2,3),true,(192527/1000000)⟩, ⟨areaIndex (2,5,9),true,(69923/500000)⟩,
   ⟨areaIndex (1,2,4),true,(104171/500000)⟩, ⟨areaIndex (5,8,9),true,(143383/500000)⟩, ⟨areaIndex (4,5,9),false,(140331/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[313, 324, 64, 20, 27, 304, 40],⟨areaIndex (2,4,8),false,(429161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[314, 325, 65, 21, 43, 53],⟨areaIndex (3,8,9),true,(10177/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,4,9, true⟩,[315, 326, 66, 22, 21, 303, 47],⟨areaIndex (4,8,9),false,(116741/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,5,9, true⟩,[316, 327, 67, 23, 42, 303],⟨areaIndex (5,8,9),false,(440693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[67, 27, 41, 29, 362, 21, 345],⟨areaIndex (1,2,7),true,(43899/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[313, 18, 37, 9, 346, 339, 52],⟨areaIndex (2,7,9),true,(62021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[68, 328, 343, 10, 362, 60, 35],⟨areaIndex (0,4,7),true,(67151/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[69, 329, 344, 11, 362, 60, 71],⟨areaIndex (0,5,7),true,(134889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,4,5, false⟩,[68, 31, 43, 345, 346, 329, 53],⟨areaIndex (4,5,7),true,(122777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[313, 43, 340, 42, 35, 62, 356],⟨areaIndex (0,5,8),true,(153329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[314, 44, 341, 43, 362, 322, 321],⟨areaIndex (0,8,9),false,(732891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[315, 45, 342, 44, 18, 319],⟨areaIndex (1,3,8),false,(47509/100000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(47509/100000)⟩, ⟨areaIndex (0,8,9),false,(732891/1000000)⟩, ⟨areaIndex (0,5,8),true,(153329/500000)⟩,
   ⟨areaIndex (4,5,7),true,(122777/1000000)⟩, ⟨areaIndex (0,5,7),true,(134889/500000)⟩, ⟨areaIndex (0,4,7),true,(67151/250000)⟩,
   ⟨areaIndex (2,7,9),true,(62021/500000)⟩, ⟨areaIndex (1,2,7),true,(43899/250000)⟩, ⟨areaIndex (5,8,9),false,(440693/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(116741/500000)⟩, ⟨areaIndex (3,8,9),true,(10177/40000)⟩, ⟨areaIndex (2,4,8),false,(429161/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[316, 46, 343, 45, 18, 27, 350],⟨areaIndex (1,5,8),true,(78413/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[317, 47, 344, 46, 354, 319, 318],⟨areaIndex (1,8,9),false,(178493/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[318, 48, 345, 47, 316, 315],⟨areaIndex (3,8,9),false,(11059/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[319, 49, 346, 48, 256, 257],⟨areaIndex (4,5,8),false,(210943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[15, 336, 345, 348, 257, 0],⟨areaIndex (4,5,7),false,(219091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[317, 27, 15, 341, 260, 351],⟨areaIndex (2,3,8),false,(479009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,4,8, false⟩,[14, 41, 335, 42, 2, 15],⟨areaIndex (4,7,8),false,(89663/500000)⟩⟩, .regular ⟨.polynomial 58,[44, 339],⟨areaIndex (0,3,4),true,(699263/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[45, 44],⟨areaIndex (0,3,5),true,(352261/500000)⟩⟩, .regular ⟨.polynomial 0,[343, 44],⟨areaIndex (3,5,9),true,(695357/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[15, 59, 341],⟨areaIndex (0,4,9),true,(117689/200000)⟩⟩, .regular ⟨.polynomial 61,[18, 360, 352],⟨areaIndex (1,2,8),true,(90399/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(90399/250000)⟩, ⟨areaIndex (0,4,9),true,(117689/200000)⟩, ⟨areaIndex (3,5,9),true,(695357/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(352261/500000)⟩, ⟨areaIndex (0,3,4),true,(699263/1000000)⟩, ⟨areaIndex (4,7,8),false,(89663/500000)⟩,
   ⟨areaIndex (2,3,8),false,(479009/1000000)⟩, ⟨areaIndex (4,5,7),false,(219091/1000000)⟩, ⟨areaIndex (4,5,8),false,(210943/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(11059/25000)⟩, ⟨areaIndex (1,8,9),false,(178493/250000)⟩, ⟨areaIndex (1,5,8),true,(78413/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 62,[38, 11, 348],⟨areaIndex (1,3,5),true,(360153/500000)⟩⟩, .regular ⟨.polynomial 63,[29, 362, 347],⟨areaIndex (1,3,8),true,(314009/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[14, 363, 348],⟨areaIndex (1,3,7),false,(28909/100000)⟩⟩, .regular ⟨.polynomial 64,[359, 21, 346],⟨areaIndex (2,4,9),true,(155021/500000)⟩⟩,
   .regular ⟨.polynomial 66,[19, 347, 345],⟨areaIndex (4,5,9),true,(308777/1000000)⟩⟩, .regular ⟨.polynomial 86,[386, 365, 9, 36, 337],⟨areaIndex (0,2,3),true,(33473/125000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 8, 9, 364, 273],⟨areaIndex (0,3,9),true,(8673/31250)⟩⟩, .regular ⟨.polynomial 68,[345, 272, 58, 359, 367],⟨areaIndex (0,4,5),false,(34109/100000)⟩⟩,
   .regular ⟨.polynomial 87,[59, 3, 379, 4, 343],⟨areaIndex (2,4,5),true,(7481/62500)⟩⟩, .regular ⟨.polynomial 88,[26, 362, 58, 365, 14],⟨areaIndex (0,2,7),true,(23857/125000)⟩⟩,
   .regular ⟨.polynomial 70,[27, 351, 26, 353, 17],⟨areaIndex (0,7,9),true,(228533/1000000)⟩⟩, .regular ⟨.polynomial 71,[67, 364, 372, 367, 16],⟨areaIndex (1,2,7),true,(88087/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(88087/500000)⟩, ⟨areaIndex (0,7,9),true,(228533/1000000)⟩, ⟨areaIndex (0,2,7),true,(23857/125000)⟩,
   ⟨areaIndex (2,4,5),true,(7481/62500)⟩, ⟨areaIndex (0,4,5),false,(34109/100000)⟩, ⟨areaIndex (0,3,9),true,(8673/31250)⟩,
   ⟨areaIndex (0,2,3),true,(33473/125000)⟩, ⟨areaIndex (4,5,9),true,(308777/1000000)⟩, ⟨areaIndex (2,4,9),true,(155021/500000)⟩,
   ⟨areaIndex (1,3,7),false,(28909/100000)⟩, ⟨areaIndex (1,3,8),true,(314009/1000000)⟩, ⟨areaIndex (1,3,5),true,(360153/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 72,[68, 353, 67, 355, 19],⟨areaIndex (1,7,9),true,(221319/1000000)⟩⟩, .regular ⟨.polynomial 89,[57, 358, 66, 361, 38],⟨areaIndex (3,4,8),true,(104827/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[14, 0, 12, 369, 38],⟨areaIndex (2,3,8),true,(270259/1000000)⟩⟩, .regular ⟨.polynomial 92,[393, 11, 16, 380, 344],⟨areaIndex (0,2,9),true,(93431/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[376, 377, 2, 4, 371, 44, 22],⟨areaIndex (1,4,7),true,(123927/500000)⟩⟩, .regular ⟨.polynomial 29,[365, 4, 51, 45, 19, 378, 26],⟨areaIndex (1,5,7),true,(275701/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[22, 371, 4, 8, 62, 374, 44],⟨areaIndex (2,3,7),true,(61473/250000)⟩⟩, .regular ⟨.polynomial 35,[70, 367, 374, 22, 64, 371, 286],⟨areaIndex (0,4,8),true,(9/32)⟩⟩,
   .regular ⟨.polynomial 36,[53, 368, 375, 19, 20, 372, 287],⟨areaIndex (1,4,8),true,(28001/100000)⟩⟩, .regular ⟨.polynomial 77,[403, 58, 54, 394, 401, 2, 18],⟨areaIndex (0,2,4),true,(125153/500000)⟩⟩,
   .regular ⟨.polynomial 78,[404, 58, 52, 395, 401, 3, 19],⟨areaIndex (0,2,5),true,(58121/250000)⟩⟩, .regular ⟨.polynomial 37,[404, 367, 27, 384, 403, 369, 355],⟨areaIndex (0,7,8),true,(49707/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(49707/500000)⟩, ⟨areaIndex (0,2,5),true,(58121/250000)⟩, ⟨areaIndex (0,2,4),true,(125153/500000)⟩,
   ⟨areaIndex (1,4,8),true,(28001/100000)⟩, ⟨areaIndex (0,4,8),true,(9/32)⟩, ⟨areaIndex (2,3,7),true,(61473/250000)⟩,
   ⟨areaIndex (1,5,7),true,(275701/1000000)⟩, ⟨areaIndex (1,4,7),true,(123927/500000)⟩, ⟨areaIndex (0,2,9),true,(93431/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(270259/1000000)⟩, ⟨areaIndex (3,4,8),true,(104827/1000000)⟩, ⟨areaIndex (1,7,9),true,(221319/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 38,[376, 0, 395, 370, 27, 368, 362],⟨areaIndex (5,7,8),true,(49131/500000)⟩⟩, .regular ⟨.polynomial 80,[27, 378, 57, 371, 383, 0, 292],⟨areaIndex (7,8,9),true,(95713/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[53, 399, 23],⟨areaIndex (0,1,3),false,(555983/1000000)⟩⟩, .regular ⟨.polynomial 40,[17, 3, 380],⟨areaIndex (0,2,8),true,(38327/100000)⟩⟩,
   .regular ⟨.polynomial 41,[401, 4, 374],⟨areaIndex (0,3,8),true,(142707/500000)⟩⟩, .regular ⟨.polynomial 42,[46, 18, 372],⟨areaIndex (0,4,9),true,(590137/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[44, 72, 50],⟨areaIndex (0,5,9),true,(143863/500000)⟩⟩, .regular ⟨.polynomial 90,[7, 20, 5],⟨areaIndex (0,8,9),true,(21183/50000)⟩⟩,
   .regular ⟨.polynomial 94,[32, 11, 55],⟨areaIndex (1,2,4),true,(42489/200000)⟩⟩, .regular ⟨.polynomial 43,[21, 394, 386],⟨areaIndex (1,2,8),true,(181087/500000)⟩⟩,
   .regular ⟨.polynomial 44,[32, 13, 20],⟨areaIndex (1,3,4),true,(349423/500000)⟩⟩, .regular ⟨.polynomial 82,[33, 46, 383],⟨areaIndex (1,3,5),true,(720661/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(720661/1000000)⟩, ⟨areaIndex (1,3,4),true,(349423/500000)⟩, ⟨areaIndex (1,2,8),true,(181087/500000)⟩,
   ⟨areaIndex (1,2,4),true,(42489/200000)⟩, ⟨areaIndex (0,8,9),true,(21183/50000)⟩, ⟨areaIndex (0,5,9),true,(143863/500000)⟩,
   ⟨areaIndex (0,4,9),true,(590137/1000000)⟩, ⟨areaIndex (0,3,8),true,(142707/500000)⟩, ⟨areaIndex (0,2,8),true,(38327/100000)⟩,
   ⟨areaIndex (0,1,3),false,(555983/1000000)⟩, ⟨areaIndex (7,8,9),true,(95713/1000000)⟩, ⟨areaIndex (5,7,8),true,(49131/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 48,[22, 382, 380],⟨areaIndex (3,4,7),true,(290827/1000000)⟩⟩, .regular ⟨.polynomial 49,[385, 383, 12],⟨areaIndex (3,5,7),true,(142131/500000)⟩⟩,
   .regular ⟨.polynomial 83,[46, 380, 58],⟨areaIndex (4,5,9),false,(139659/250000)⟩⟩, .regular ⟨.polynomial 51,[14, 380, 13],⟨areaIndex (5,8,9),true,(11479/40000)⟩⟩,
   .support 84 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [36, 1] ⟨areaIndex (2,5,9),true,(28147/200000)⟩, .support 54 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [7, 53] ⟨areaIndex (1,2,3),true,(193977/1000000)⟩,
   .regular ⟨.polynomial 55,[0],⟨areaIndex (1,2,5),true,(193977/1000000)⟩⟩, .regular ⟨.polynomial 85,[35],⟨areaIndex (0,1,5),false,(34109/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[382, 7, 61, 417, 425, 9],⟨areaIndex (1,3,7),true,(64163/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,1, true⟩,[382, 7, 61, 418, 18, 1],⟨areaIndex (0,1,7),false,(8843/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[383, 394, 60, 17, 384, 417],⟨areaIndex (0,4,8),false,(226891/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[384, 395, 61, 18, 384],⟨areaIndex (0,5,8),false,(20071/40000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(20071/40000)⟩, ⟨areaIndex (0,4,8),false,(226891/500000)⟩, ⟨areaIndex (0,1,7),false,(8843/25000)⟩,
   ⟨areaIndex (1,3,7),true,(64163/500000)⟩, ⟨areaIndex (0,1,5),false,(34109/100000)⟩, ⟨areaIndex (1,2,5),true,(193977/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(193977/1000000)⟩, ⟨areaIndex (2,5,9),true,(28147/200000)⟩, ⟨areaIndex (5,8,9),true,(11479/40000)⟩,
   ⟨areaIndex (4,5,9),false,(139659/250000)⟩, ⟨areaIndex (3,5,7),true,(142131/500000)⟩, ⟨areaIndex (3,4,7),true,(290827/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[385, 396, 62, 19, 428, 380, 410],⟨areaIndex (1,4,8),false,(232209/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[386, 397, 63, 20, 27, 377, 40],⟨areaIndex (2,4,8),false,(17131/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[387, 398, 64, 21, 43, 52],⟨areaIndex (3,8,9),true,(254803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,4,9, true⟩,[388, 399, 65, 22, 21, 376, 46],⟨areaIndex (4,8,9),false,(46631/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,5,9, true⟩,[389, 400, 66, 23, 21, 376],⟨areaIndex (5,8,9),false,(219959/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[66, 27, 42, 29, 435, 19, 418],⟨areaIndex (1,2,7),true,(88467/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[386, 17, 37, 9, 419, 412, 50],⟨areaIndex (2,7,9),true,(62071/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[67, 401, 416, 10, 435, 59, 35],⟨areaIndex (0,4,7),true,(269287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[68, 402, 417, 11, 435, 59, 70],⟨areaIndex (0,5,7),true,(270417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,5, false⟩,[67, 31, 44, 418, 419, 402, 52],⟨areaIndex (4,5,7),true,(122803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[386, 44, 413, 43, 35, 61, 429],⟨areaIndex (0,5,8),true,(76741/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[387, 45, 414, 44, 43, 395, 394],⟨areaIndex (0,8,9),false,(732327/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(732327/1000000)⟩, ⟨areaIndex (0,5,8),true,(76741/250000)⟩, ⟨areaIndex (4,5,7),true,(122803/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(270417/1000000)⟩, ⟨areaIndex (0,4,7),true,(269287/1000000)⟩, ⟨areaIndex (2,7,9),true,(62071/500000)⟩,
   ⟨areaIndex (1,2,7),true,(88467/500000)⟩, ⟨areaIndex (5,8,9),false,(219959/500000)⟩, ⟨areaIndex (4,8,9),false,(46631/200000)⟩,
   ⟨areaIndex (3,8,9),true,(254803/1000000)⟩, ⟨areaIndex (2,4,8),false,(17131/40000)⟩, ⟨areaIndex (1,4,8),false,(232209/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[388, 46, 415, 45, 18, 392],⟨areaIndex (1,3,8),false,(59293/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[389, 47, 416, 46, 18, 25, 423],⟨areaIndex (1,5,8),true,(314549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[390, 48, 417, 47, 427, 392, 391],⟨areaIndex (1,8,9),false,(713453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[391, 49, 418, 48, 389, 388],⟨areaIndex (3,8,9),false,(221119/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[392, 50, 419, 49, 329, 330],⟨areaIndex (4,5,8),false,(8419/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[15, 409, 418, 421, 330, 0],⟨areaIndex (4,5,7),false,(218809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[390, 26, 15, 414, 333, 424],⟨areaIndex (2,3,8),false,(23939/50000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,4,8, false⟩,[14, 41, 408, 42, 2, 15],⟨areaIndex (4,7,8),false,(178931/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[44, 412],⟨areaIndex (0,3,4),true,(10926/15625)⟩⟩, .regular ⟨.polynomial 59,[45, 44],⟨areaIndex (0,3,5),true,(352263/500000)⟩⟩,
   .regular ⟨.polynomial 0,[416, 44],⟨areaIndex (3,5,9),true,(695563/1000000)⟩⟩, .regular ⟨.polynomial 91,[15, 60, 414],⟨areaIndex (0,4,9),true,(29541/50000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(29541/50000)⟩, ⟨areaIndex (3,5,9),true,(695563/1000000)⟩, ⟨areaIndex (0,3,5),true,(352263/500000)⟩,
   ⟨areaIndex (0,3,4),true,(10926/15625)⟩, ⟨areaIndex (4,7,8),false,(178931/1000000)⟩, ⟨areaIndex (2,3,8),false,(23939/50000)⟩,
   ⟨areaIndex (4,5,7),false,(218809/1000000)⟩, ⟨areaIndex (4,5,8),false,(8419/40000)⟩, ⟨areaIndex (3,8,9),false,(221119/500000)⟩,
   ⟨areaIndex (1,8,9),false,(713453/1000000)⟩, ⟨areaIndex (1,5,8),true,(314549/1000000)⟩, ⟨areaIndex (1,3,8),false,(59293/125000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 61,[18, 433, 425],⟨areaIndex (1,2,8),true,(181467/500000)⟩⟩, .regular ⟨.polynomial 62,[71, 11, 421],⟨areaIndex (1,3,5),true,(360779/500000)⟩⟩,
   .regular ⟨.polynomial 63,[29, 435, 420],⟨areaIndex (1,3,8),true,(157163/500000)⟩⟩, .regular ⟨.polynomial 63,[14, 436, 421],⟨areaIndex (1,3,7),false,(36043/125000)⟩⟩,
   .regular ⟨.polynomial 64,[432, 21, 419],⟨areaIndex (2,4,9),true,(155071/500000)⟩⟩, .regular ⟨.polynomial 95,[63, 26, 419],⟨areaIndex (3,4,9),true,(45263/100000)⟩⟩,
   .regular ⟨.polynomial 66,[20, 421, 419],⟨areaIndex (4,5,9),true,(308803/1000000)⟩⟩, .regular ⟨.polynomial 86,[460, 439, 10, 37, 411],⟨areaIndex (0,2,3),true,(134459/500000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 9, 10, 438, 347],⟨areaIndex (0,3,9),true,(278467/1000000)⟩⟩, .regular ⟨.polynomial 68,[419, 346, 59, 433, 441],⟨areaIndex (0,4,5),false,(340757/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[60, 3, 453, 5, 417],⟨areaIndex (2,4,5),true,(60293/500000)⟩⟩, .regular ⟨.polynomial 88,[27, 436, 59, 439, 15],⟨areaIndex (0,2,7),true,(191633/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(191633/1000000)⟩, ⟨areaIndex (2,4,5),true,(60293/500000)⟩, ⟨areaIndex (0,4,5),false,(340757/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(278467/1000000)⟩, ⟨areaIndex (0,2,3),true,(134459/500000)⟩, ⟨areaIndex (4,5,9),true,(308803/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(45263/100000)⟩, ⟨areaIndex (2,4,9),true,(155071/500000)⟩, ⟨areaIndex (1,3,7),false,(36043/125000)⟩,
   ⟨areaIndex (1,3,8),true,(157163/500000)⟩, ⟨areaIndex (1,3,5),true,(360779/500000)⟩, ⟨areaIndex (1,2,8),true,(181467/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 70,[28, 425, 27, 427, 18],⟨areaIndex (0,7,9),true,(229389/1000000)⟩⟩, .regular ⟨.polynomial 71,[68, 438, 446, 441, 17],⟨areaIndex (1,2,7),true,(4429/25000)⟩⟩,
   .regular ⟨.polynomial 72,[69, 427, 68, 429, 20],⟨areaIndex (1,7,9),true,(8901/40000)⟩⟩, .regular ⟨.polynomial 89,[58, 432, 67, 435, 39],⟨areaIndex (3,4,8),true,(52513/500000)⟩⟩,
   .regular ⟨.polynomial 73,[15, 0, 13, 443, 39],⟨areaIndex (2,3,8),true,(270907/1000000)⟩⟩, .regular ⟨.polynomial 92,[467, 12, 17, 454, 418],⟨areaIndex (0,2,9),true,(11711/125000)⟩⟩,
   .regular ⟨.polynomial 26,[450, 451, 2, 4, 445, 45, 23],⟨areaIndex (1,4,7),true,(124223/500000)⟩⟩, .regular ⟨.polynomial 29,[439, 4, 51, 46, 20, 452, 27],⟨areaIndex (1,5,7),true,(276341/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[23, 445, 4, 8, 63, 448, 45],⟨areaIndex (2,3,7),true,(61539/250000)⟩⟩, .regular ⟨.polynomial 35,[71, 441, 448, 23, 65, 445, 360],⟨areaIndex (0,4,8),true,(281681/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[61, 442, 449, 20, 21, 446, 361],⟨areaIndex (1,4,8),true,(280953/1000000)⟩⟩, .regular ⟨.polynomial 77,[477, 58, 62, 468, 475, 2, 19],⟨areaIndex (0,2,4),true,(6313/25000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(6313/25000)⟩, ⟨areaIndex (1,4,8),true,(280953/1000000)⟩, ⟨areaIndex (0,4,8),true,(281681/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(61539/250000)⟩, ⟨areaIndex (1,5,7),true,(276341/1000000)⟩, ⟨areaIndex (1,4,7),true,(124223/500000)⟩,
   ⟨areaIndex (0,2,9),true,(11711/125000)⟩, ⟨areaIndex (2,3,8),true,(270907/1000000)⟩, ⟨areaIndex (3,4,8),true,(52513/500000)⟩,
   ⟨areaIndex (1,7,9),true,(8901/40000)⟩, ⟨areaIndex (1,2,7),true,(4429/25000)⟩, ⟨areaIndex (0,7,9),true,(229389/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 78,[478, 58, 53, 469, 475, 3, 20],⟨areaIndex (0,2,5),true,(5841/25000)⟩⟩, .regular ⟨.polynomial 96,[52, 439, 458, 19, 22, 440, 426],⟨areaIndex (3,7,8),true,(93097/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[479, 442, 29, 459, 478, 0, 430],⟨areaIndex (0,7,8),true,(3977/40000)⟩⟩, .regular ⟨.polynomial 38,[451, 0, 470, 1, 29, 443, 437],⟨areaIndex (5,7,8),true,(49137/500000)⟩⟩,
   .regular ⟨.polynomial 80,[29, 453, 59, 2, 458, 0, 367],⟨areaIndex (7,8,9),true,(47921/500000)⟩⟩, .regular ⟨.polynomial 81,[55, 474, 25],⟨areaIndex (0,1,3),false,(68633/125000)⟩⟩,
   .regular ⟨.polynomial 40,[18, 3, 455],⟨areaIndex (0,2,8),true,(192029/500000)⟩⟩, .regular ⟨.polynomial 41,[476, 4, 5],⟨areaIndex (0,3,8),true,(142761/500000)⟩⟩,
   .regular ⟨.polynomial 42,[48, 19, 447],⟨areaIndex (0,4,9),true,(147919/250000)⟩⟩, .regular ⟨.polynomial 93,[46, 73, 52],⟨areaIndex (0,5,9),true,(145353/500000)⟩⟩,
   .regular ⟨.polynomial 90,[7, 21, 5],⟨areaIndex (0,8,9),true,(26541/62500)⟩⟩, .regular ⟨.polynomial 94,[34, 12, 57],⟨areaIndex (1,2,4),true,(53903/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(53903/250000)⟩, ⟨areaIndex (0,8,9),true,(26541/62500)⟩, ⟨areaIndex (0,5,9),true,(145353/500000)⟩,
   ⟨areaIndex (0,4,9),true,(147919/250000)⟩, ⟨areaIndex (0,3,8),true,(142761/500000)⟩, ⟨areaIndex (0,2,8),true,(192029/500000)⟩,
   ⟨areaIndex (0,1,3),false,(68633/125000)⟩, ⟨areaIndex (7,8,9),true,(47921/500000)⟩, ⟨areaIndex (5,7,8),true,(49137/500000)⟩,
   ⟨areaIndex (0,7,8),true,(3977/40000)⟩, ⟨areaIndex (3,7,8),true,(93097/1000000)⟩, ⟨areaIndex (0,2,5),true,(5841/25000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 43,[22, 469, 461],⟨areaIndex (1,2,8),true,(9079/25000)⟩⟩, .regular ⟨.polynomial 44,[34, 14, 21],⟨areaIndex (1,3,4),true,(140061/200000)⟩⟩,
   .regular ⟨.polynomial 82,[35, 48, 458],⟨areaIndex (1,3,5),true,(231/320)⟩⟩, .regular ⟨.polynomial 45,[66, 472, 13],⟨areaIndex (1,3,8),true,(314423/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[24, 14, 456],⟨areaIndex (3,4,7),true,(291123/1000000)⟩⟩, .regular ⟨.polynomial 49,[461, 15, 13],⟨areaIndex (3,5,7),true,(284371/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[49, 456, 61],⟨areaIndex (4,5,9),false,(557393/1000000)⟩⟩, .regular ⟨.polynomial 51,[15, 456, 14],⟨areaIndex (5,8,9),true,(71779/250000)⟩⟩,
   .support 84 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [39, 1] ⟨areaIndex (2,5,9),true,(141157/1000000)⟩, .support 54 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [8, 56] ⟨areaIndex (1,2,3),true,(19477/100000)⟩,
   .regular ⟨.polynomial 55,[0],⟨areaIndex (1,2,5),true,(19477/100000)⟩⟩, .regular ⟨.polynomial 85,[37],⟨areaIndex (0,1,5),false,(340757/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,1,5),false,(340757/1000000)⟩, ⟨areaIndex (1,2,5),true,(19477/100000)⟩, ⟨areaIndex (1,2,3),true,(19477/100000)⟩,
   ⟨areaIndex (2,5,9),true,(141157/1000000)⟩, ⟨areaIndex (5,8,9),true,(71779/250000)⟩, ⟨areaIndex (4,5,9),false,(557393/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(284371/1000000)⟩, ⟨areaIndex (3,4,7),true,(291123/1000000)⟩, ⟨areaIndex (1,3,8),true,(314423/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(231/320)⟩, ⟨areaIndex (1,3,4),true,(140061/200000)⟩, ⟨areaIndex (1,2,8),true,(9079/25000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[458, 7, 64, 493, 501, 10],⟨areaIndex (1,3,7),true,(128539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,1, true⟩,[458, 7, 64, 494, 19, 1],⟨areaIndex (0,1,7),false,(10927/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[459, 470, 63, 18, 460, 493],⟨areaIndex (0,4,8),false,(226833/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[460, 471, 64, 19, 460],⟨areaIndex (0,5,8),false,(501667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[461, 472, 65, 20, 504, 456, 486],⟨areaIndex (1,4,8),false,(92859/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[462, 473, 66, 21, 29, 453, 42],⟨areaIndex (2,4,8),false,(427631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[463, 474, 67, 22, 45, 55],⟨areaIndex (3,8,9),true,(127527/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,4,9, true⟩,[464, 475, 68, 23, 22, 452, 48],⟨areaIndex (4,8,9),false,(232861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,5,9, true⟩,[465, 476, 69, 24, 22, 452],⟨areaIndex (5,8,9),false,(219751/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[69, 28, 44, 30, 511, 20, 494],⟨areaIndex (1,2,7),true,(177623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[462, 17, 39, 9, 495, 488, 53],⟨areaIndex (2,7,9),true,(7763/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[70, 33, 492, 10, 511, 62, 37],⟨areaIndex (0,4,7),true,(13487/50000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(13487/50000)⟩, ⟨areaIndex (2,7,9),true,(7763/62500)⟩, ⟨areaIndex (1,2,7),true,(177623/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(219751/500000)⟩, ⟨areaIndex (4,8,9),false,(232861/1000000)⟩, ⟨areaIndex (3,8,9),true,(127527/500000)⟩,
   ⟨areaIndex (2,4,8),false,(427631/1000000)⟩, ⟨areaIndex (1,4,8),false,(92859/200000)⟩, ⟨areaIndex (0,5,8),false,(501667/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(226833/500000)⟩, ⟨areaIndex (0,1,7),false,(10927/31250)⟩, ⟨areaIndex (1,3,7),true,(128539/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[71, 34, 493, 11, 511, 62, 73],⟨areaIndex (0,5,7),true,(67719/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,5, false⟩,[70, 32, 46, 494, 495, 478, 54],⟨areaIndex (4,5,7),true,(12283/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[462, 46, 489, 45, 37, 64, 505],⟨areaIndex (0,5,8),true,(153569/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[463, 47, 490, 46, 45, 471, 470],⟨areaIndex (0,8,9),false,(91509/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[464, 48, 491, 47, 18, 468],⟨areaIndex (1,3,8),false,(473997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[465, 49, 492, 48, 18, 26, 499],⟨areaIndex (1,5,8),true,(315057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[466, 50, 493, 49, 503, 468, 467],⟨areaIndex (1,8,9),false,(356613/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[467, 51, 494, 50, 465, 464],⟨areaIndex (3,8,9),false,(55273/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[468, 52, 495, 51, 405, 406],⟨areaIndex (4,5,8),false,(105123/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[15, 485, 494, 497, 406, 0],⟨areaIndex (4,5,7),false,(54657/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[466, 26, 15, 490, 409, 500],⟨areaIndex (2,3,8),false,(14957/31250)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,4,8, false⟩,[14, 42, 484, 43, 2, 15],⟨areaIndex (4,7,8),false,(5583/31250)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(5583/31250)⟩, ⟨areaIndex (2,3,8),false,(14957/31250)⟩, ⟨areaIndex (4,5,7),false,(54657/250000)⟩,
   ⟨areaIndex (4,5,8),false,(105123/500000)⟩, ⟨areaIndex (3,8,9),false,(55273/125000)⟩, ⟨areaIndex (1,8,9),false,(356613/500000)⟩,
   ⟨areaIndex (1,5,8),true,(315057/1000000)⟩, ⟨areaIndex (1,3,8),false,(473997/1000000)⟩, ⟨areaIndex (0,8,9),false,(91509/125000)⟩,
   ⟨areaIndex (0,5,8),true,(153569/500000)⟩, ⟨areaIndex (4,5,7),true,(12283/100000)⟩, ⟨areaIndex (0,5,7),true,(67719/250000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 58,[45, 488],⟨areaIndex (0,3,4),true,(27971/40000)⟩⟩, .regular ⟨.polynomial 59,[46, 45],⟨areaIndex (0,3,5),true,(704549/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[48, 45],⟨areaIndex (3,5,9),true,(695789/1000000)⟩⟩, .regular ⟨.polynomial 91,[15, 62, 490],⟨areaIndex (0,4,9),true,(592129/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[18, 509, 501],⟨areaIndex (1,2,8),true,(363623/1000000)⟩⟩, .regular ⟨.polynomial 97,[37, 54, 61],⟨areaIndex (1,3,4),true,(350201/500000)⟩⟩,
   .regular ⟨.polynomial 62,[38, 12, 498],⟨areaIndex (1,3,5),true,(9031/12500)⟩⟩, .regular ⟨.polynomial 63,[30, 512, 53],⟨areaIndex (1,3,8),true,(78659/250000)⟩⟩,
   .regular ⟨.polynomial 63,[15, 513, 54],⟨areaIndex (1,3,7),false,(2879/10000)⟩⟩, .regular ⟨.polynomial 64,[509, 22, 496],⟨areaIndex (2,4,9),true,(4847/15625)⟩⟩,
   .regular ⟨.polynomial 95,[66, 27, 496],⟨areaIndex (3,4,9),true,(11327/25000)⟩⟩, .regular ⟨.polynomial 66,[21, 498, 496],⟨areaIndex (4,5,9),true,(30883/100000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(30883/100000)⟩, ⟨areaIndex (3,4,9),true,(11327/25000)⟩, ⟨areaIndex (2,4,9),true,(4847/15625)⟩,
   ⟨areaIndex (1,3,7),false,(2879/10000)⟩, ⟨areaIndex (1,3,8),true,(78659/250000)⟩, ⟨areaIndex (1,3,5),true,(9031/12500)⟩,
   ⟨areaIndex (1,3,4),true,(350201/500000)⟩, ⟨areaIndex (1,2,8),true,(363623/1000000)⟩, ⟨areaIndex (0,4,9),true,(592129/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(695789/1000000)⟩, ⟨areaIndex (0,3,5),true,(704549/1000000)⟩, ⟨areaIndex (0,3,4),true,(27971/40000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 86,[537, 516, 11, 38, 488],⟨areaIndex (0,2,3),true,(13477/50000)⟩⟩, .regular ⟨.polynomial 7,[538, 44, 530, 7, 495],⟨areaIndex (1,3,7),true,(128549/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 11, 12, 516, 425],⟨areaIndex (0,3,9),true,(139507/500000)⟩⟩, .regular ⟨.polynomial 68,[497, 424, 63, 511, 519],⟨areaIndex (0,4,5),false,(17023/50000)⟩⟩,
   .regular ⟨.polynomial 87,[64, 4, 531, 6, 495],⟨areaIndex (2,4,5),true,(121377/1000000)⟩⟩, .regular ⟨.polynomial 88,[29, 514, 62, 517, 17],⟨areaIndex (0,2,7),true,(19217/100000)⟩⟩,
   .regular ⟨.polynomial 70,[30, 503, 29, 505, 20],⟨areaIndex (0,7,9),true,(229967/1000000)⟩⟩, .regular ⟨.polynomial 71,[72, 516, 524, 519, 19],⟨areaIndex (1,2,7),true,(8887/50000)⟩⟩,
   .regular ⟨.polynomial 72,[73, 505, 72, 507, 22],⟨areaIndex (1,7,9),true,(223233/1000000)⟩⟩, .regular ⟨.polynomial 89,[61, 510, 71, 513, 41],⟨areaIndex (3,4,8),true,(105149/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[17, 0, 14, 521, 41],⟨areaIndex (2,3,8),true,(135709/500000)⟩⟩, .regular ⟨.polynomial 92,[545, 13, 19, 532, 496],⟨areaIndex (0,2,9),true,(93831/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(93831/1000000)⟩, ⟨areaIndex (2,3,8),true,(135709/500000)⟩, ⟨areaIndex (3,4,8),true,(105149/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(223233/1000000)⟩, ⟨areaIndex (1,2,7),true,(8887/50000)⟩, ⟨areaIndex (0,7,9),true,(229967/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(19217/100000)⟩, ⟨areaIndex (2,4,5),true,(121377/1000000)⟩, ⟨areaIndex (0,4,5),false,(17023/50000)⟩,
   ⟨areaIndex (0,3,9),true,(139507/500000)⟩, ⟨areaIndex (1,3,7),true,(128549/1000000)⟩, ⟨areaIndex (0,2,3),true,(13477/50000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 26,[528, 529, 2, 4, 523, 10, 25],⟨areaIndex (1,4,7),true,(24883/100000)⟩⟩, .regular ⟨.polynomial 29,[517, 4, 53, 11, 22, 530, 29],⟨areaIndex (1,5,7),true,(276757/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[25, 523, 4, 8, 66, 526, 47],⟨areaIndex (2,3,7),true,(12321/50000)⟩⟩, .regular ⟨.polynomial 35,[75, 519, 526, 25, 68, 523, 438],⟨areaIndex (0,4,8),true,(70499/250000)⟩⟩,
   .regular ⟨.polynomial 36,[64, 520, 527, 21, 23, 524, 439],⟨areaIndex (1,4,8),true,(8801/31250)⟩⟩, .regular ⟨.polynomial 77,[555, 60, 65, 546, 553, 2, 20],⟨areaIndex (0,2,4),true,(2033/8000)⟩⟩,
   .regular ⟨.polynomial 78,[556, 60, 55, 547, 553, 3, 21],⟨areaIndex (0,2,5),true,(234377/1000000)⟩⟩, .regular ⟨.polynomial 96,[17, 517, 536, 20, 23, 518, 504],⟨areaIndex (3,7,8),true,(233/2500)⟩⟩,
   .regular ⟨.polynomial 37,[557, 520, 31, 537, 556, 0, 508],⟨areaIndex (0,7,8),true,(49719/500000)⟩⟩, .regular ⟨.polynomial 38,[529, 0, 548, 1, 31, 521, 515],⟨areaIndex (5,7,8),true,(9829/100000)⟩⟩,
   .regular ⟨.polynomial 80,[31, 531, 61, 2, 536, 0, 445],⟨areaIndex (7,8,9),true,(47963/500000)⟩⟩, .regular ⟨.polynomial 81,[57, 552, 26],⟨areaIndex (0,1,3),false,(136141/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(136141/250000)⟩, ⟨areaIndex (7,8,9),true,(47963/500000)⟩, ⟨areaIndex (5,7,8),true,(9829/100000)⟩,
   ⟨areaIndex (0,7,8),true,(49719/500000)⟩, ⟨areaIndex (3,7,8),true,(233/2500)⟩, ⟨areaIndex (0,2,5),true,(234377/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(2033/8000)⟩, ⟨areaIndex (1,4,8),true,(8801/31250)⟩, ⟨areaIndex (0,4,8),true,(70499/250000)⟩,
   ⟨areaIndex (2,3,7),true,(12321/50000)⟩, ⟨areaIndex (1,5,7),true,(276757/1000000)⟩, ⟨areaIndex (1,4,7),true,(24883/100000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 40,[18, 3, 533],⟨areaIndex (0,2,8),true,(12019/31250)⟩⟩, .regular ⟨.polynomial 41,[554, 4, 5],⟨areaIndex (0,3,8),true,(142819/500000)⟩⟩,
   .regular ⟨.polynomial 42,[50, 19, 525],⟨areaIndex (0,4,9),true,(592707/1000000)⟩⟩, .regular ⟨.polynomial 93,[48, 76, 54],⟨areaIndex (0,5,9),true,(73073/250000)⟩⟩,
   .regular ⟨.polynomial 90,[7, 21, 5],⟨areaIndex (0,8,9),true,(425331/1000000)⟩⟩, .regular ⟨.polynomial 94,[36, 12, 59],⟨areaIndex (1,2,4),true,(27203/125000)⟩⟩,
   .regular ⟨.polynomial 43,[22, 547, 539],⟨areaIndex (1,2,8),true,(18187/50000)⟩⟩, .regular ⟨.polynomial 44,[35, 14, 21],⟨areaIndex (1,3,4),true,(701417/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[36, 50, 536],⟨areaIndex (1,3,5),true,(722693/1000000)⟩⟩, .regular ⟨.polynomial 45,[31, 550, 13],⟨areaIndex (1,3,8),true,(314749/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[24, 14, 534],⟨areaIndex (3,4,7),true,(291349/1000000)⟩⟩, .regular ⟨.polynomial 49,[539, 15, 13],⟨areaIndex (3,5,7),true,(28449/100000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(28449/100000)⟩, ⟨areaIndex (3,4,7),true,(291349/1000000)⟩, ⟨areaIndex (1,3,8),true,(314749/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(722693/1000000)⟩, ⟨areaIndex (1,3,4),true,(701417/1000000)⟩, ⟨areaIndex (1,2,8),true,(18187/50000)⟩,
   ⟨areaIndex (1,2,4),true,(27203/125000)⟩, ⟨areaIndex (0,8,9),true,(425331/1000000)⟩, ⟨areaIndex (0,5,9),true,(73073/250000)⟩,
   ⟨areaIndex (0,4,9),true,(592707/1000000)⟩, ⟨areaIndex (0,3,8),true,(142819/500000)⟩, ⟨areaIndex (0,2,8),true,(12019/31250)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 83,[51, 534, 63],⟨areaIndex (4,5,9),false,(139187/250000)⟩⟩, .regular ⟨.polynomial 51,[15, 534, 14],⟨areaIndex (5,8,9),true,(17951/62500)⟩⟩,
   .support 84 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [40, 1] ⟨areaIndex (2,5,9),true,(141383/1000000)⟩, .support 54 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [8, 58] ⟨areaIndex (1,2,3),true,(48801/250000)⟩,
   .regular ⟨.polynomial 55,[0],⟨areaIndex (1,2,5),true,(48801/250000)⟩⟩, .regular ⟨.polynomial 85,[37],⟨areaIndex (0,1,5),false,(17023/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[536, 7, 66, 571, 579, 10],⟨areaIndex (1,3,7),true,(128701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,1, true⟩,[536, 7, 66, 572, 19, 1],⟨areaIndex (0,1,7),false,(86747/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[537, 548, 65, 18, 538, 571],⟨areaIndex (0,4,8),false,(226771/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[538, 549, 66, 19, 538],⟨areaIndex (0,5,8),false,(501551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[539, 550, 67, 20, 582, 534, 564],⟨areaIndex (1,4,8),false,(464163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[540, 551, 68, 21, 29, 531, 42],⟨areaIndex (2,4,8),false,(17083/40000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(17083/40000)⟩, ⟨areaIndex (1,4,8),false,(464163/1000000)⟩, ⟨areaIndex (0,5,8),false,(501551/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(226771/500000)⟩, ⟨areaIndex (0,1,7),false,(86747/250000)⟩, ⟨areaIndex (1,3,7),true,(128701/1000000)⟩,
   ⟨areaIndex (0,1,5),false,(17023/50000)⟩, ⟨areaIndex (1,2,5),true,(48801/250000)⟩, ⟨areaIndex (1,2,3),true,(48801/250000)⟩,
   ⟨areaIndex (2,5,9),true,(141383/1000000)⟩, ⟨areaIndex (5,8,9),true,(17951/62500)⟩, ⟨areaIndex (4,5,9),false,(139187/250000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[541, 552, 69, 22, 45, 57],⟨areaIndex (3,8,9),true,(255277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,4,9, true⟩,[542, 553, 70, 23, 22, 530, 49],⟨areaIndex (4,8,9),false,(232611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,5,9, true⟩,[543, 554, 71, 24, 22, 530],⟨areaIndex (5,8,9),false,(219613/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[71, 28, 44, 30, 589, 20, 572],⟨areaIndex (1,2,7),true,(2782/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[540, 17, 39, 9, 573, 566, 54],⟨areaIndex (2,7,9),true,(124257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[72, 33, 570, 10, 589, 64, 37],⟨areaIndex (0,4,7),true,(33751/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[73, 34, 571, 11, 589, 64, 75],⟨areaIndex (0,5,7),true,(271131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,5, false⟩,[72, 32, 46, 572, 573, 556, 55],⟨areaIndex (4,5,7),true,(24569/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[540, 46, 567, 45, 37, 66, 583],⟨areaIndex (0,5,8),true,(61451/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[541, 47, 568, 46, 45, 549, 548],⟨areaIndex (0,8,9),false,(731917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[542, 48, 569, 47, 18, 546],⟨areaIndex (1,3,8),false,(47379/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[543, 49, 570, 48, 18, 26, 577],⟨areaIndex (1,5,8),true,(157693/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(157693/500000)⟩, ⟨areaIndex (1,3,8),false,(47379/100000)⟩, ⟨areaIndex (0,8,9),false,(731917/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(61451/200000)⟩, ⟨areaIndex (4,5,7),true,(24569/200000)⟩, ⟨areaIndex (0,5,7),true,(271131/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(33751/125000)⟩, ⟨areaIndex (2,7,9),true,(124257/1000000)⟩, ⟨areaIndex (1,2,7),true,(2782/15625)⟩,
   ⟨areaIndex (5,8,9),false,(219613/500000)⟩, ⟨areaIndex (4,8,9),false,(232611/1000000)⟩, ⟨areaIndex (3,8,9),true,(255277/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[544, 50, 571, 49, 581, 546, 545],⟨areaIndex (1,8,9),false,(356543/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[545, 51, 572, 50, 543, 542],⟨areaIndex (3,8,9),false,(442151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[546, 52, 573, 51, 483, 484],⟨areaIndex (4,5,8),false,(105033/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[15, 563, 572, 575, 484, 0],⟨areaIndex (4,5,7),false,(8739/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[544, 26, 15, 568, 487, 578],⟨areaIndex (2,3,8),false,(95703/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,4,8, false⟩,[14, 42, 562, 43, 2, 15],⟨areaIndex (4,7,8),false,(44609/250000)⟩⟩,
   .regular ⟨.polynomial 58,[45, 566],⟨areaIndex (0,3,4),true,(87411/125000)⟩⟩, .regular ⟨.polynomial 59,[46, 45],⟨areaIndex (0,3,5),true,(352289/500000)⟩⟩,
   .regular ⟨.polynomial 0,[48, 45],⟨areaIndex (3,5,9),true,(86997/125000)⟩⟩, .regular ⟨.polynomial 91,[15, 62, 568],⟨areaIndex (0,4,9),true,(23719/40000)⟩⟩,
   .regular ⟨.polynomial 61,[18, 587, 579],⟨areaIndex (1,2,8),true,(22753/62500)⟩⟩, .regular ⟨.polynomial 97,[37, 54, 61],⟨areaIndex (1,3,4),true,(70153/100000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(70153/100000)⟩, ⟨areaIndex (1,2,8),true,(22753/62500)⟩, ⟨areaIndex (0,4,9),true,(23719/40000)⟩,
   ⟨areaIndex (3,5,9),true,(86997/125000)⟩, ⟨areaIndex (0,3,5),true,(352289/500000)⟩, ⟨areaIndex (0,3,4),true,(87411/125000)⟩,
   ⟨areaIndex (4,7,8),false,(44609/250000)⟩, ⟨areaIndex (2,3,8),false,(95703/200000)⟩, ⟨areaIndex (4,5,7),false,(8739/40000)⟩,
   ⟨areaIndex (4,5,8),false,(105033/500000)⟩, ⟨areaIndex (3,8,9),false,(442151/1000000)⟩, ⟨areaIndex (1,8,9),false,(356543/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 62,[38, 12, 576],⟨areaIndex (1,3,5),true,(144627/200000)⟩⟩, .regular ⟨.polynomial 63,[30, 590, 53],⟨areaIndex (1,3,8),true,(314901/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[15, 591, 54],⟨areaIndex (1,3,7),false,(28759/100000)⟩⟩, .regular ⟨.polynomial 64,[587, 22, 574],⟨areaIndex (2,4,9),true,(310257/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[66, 27, 574],⟨areaIndex (3,4,9),true,(226713/500000)⟩⟩, .regular ⟨.polynomial 66,[21, 576, 574],⟨areaIndex (4,5,9),true,(61769/200000)⟩⟩,
   .regular ⟨.polynomial 86,[615, 594, 11, 38, 566],⟨areaIndex (0,2,3),true,(134941/500000)⟩⟩, .regular ⟨.polynomial 7,[616, 44, 608, 7, 573],⟨areaIndex (1,3,7),true,(128713/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 11, 12, 594, 503],⟨areaIndex (0,3,9),true,(55867/200000)⟩⟩, .regular ⟨.polynomial 68,[575, 502, 63, 589, 597],⟨areaIndex (0,4,5),false,(68049/200000)⟩⟩,
   .regular ⟨.polynomial 87,[64, 4, 609, 6, 573],⟨areaIndex (2,4,5),true,(2439/20000)⟩⟩, .regular ⟨.polynomial 88,[29, 592, 62, 595, 17],⟨areaIndex (0,2,7),true,(192553/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(192553/1000000)⟩, ⟨areaIndex (2,4,5),true,(2439/20000)⟩, ⟨areaIndex (0,4,5),false,(68049/200000)⟩,
   ⟨areaIndex (0,3,9),true,(55867/200000)⟩, ⟨areaIndex (1,3,7),true,(128713/1000000)⟩, ⟨areaIndex (0,2,3),true,(134941/500000)⟩,
   ⟨areaIndex (4,5,9),true,(61769/200000)⟩, ⟨areaIndex (3,4,9),true,(226713/500000)⟩, ⟨areaIndex (2,4,9),true,(310257/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(28759/100000)⟩, ⟨areaIndex (1,3,8),true,(314901/1000000)⟩, ⟨areaIndex (1,3,5),true,(144627/200000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 70,[30, 581, 29, 583, 20],⟨areaIndex (0,7,9),true,(4607/20000)⟩⟩, .regular ⟨.polynomial 71,[72, 594, 602, 597, 19],⟨areaIndex (1,2,7),true,(2227/12500)⟩⟩,
   .regular ⟨.polynomial 72,[73, 583, 72, 585, 22],⟨areaIndex (1,7,9),true,(22373/100000)⟩⟩, .regular ⟨.polynomial 89,[61, 588, 71, 591, 41],⟨areaIndex (3,4,8),true,(105253/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[17, 0, 14, 599, 41],⟨areaIndex (2,3,8),true,(33979/125000)⟩⟩, .regular ⟨.polynomial 92,[623, 13, 19, 610, 574],⟨areaIndex (0,2,9),true,(23481/250000)⟩⟩,
   .regular ⟨.polynomial 26,[606, 607, 2, 4, 601, 10, 25],⟨areaIndex (1,4,7),true,(124557/500000)⟩⟩, .regular ⟨.polynomial 29,[595, 4, 53, 11, 22, 608, 29],⟨areaIndex (1,5,7),true,(277057/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[25, 601, 4, 8, 66, 604, 47],⟨areaIndex (2,3,7),true,(246647/1000000)⟩⟩, .regular ⟨.polynomial 35,[75, 597, 604, 25, 68, 601, 516],⟨areaIndex (0,4,8),true,(141113/500000)⟩⟩,
   .regular ⟨.polynomial 36,[64, 598, 605, 21, 23, 602, 517],⟨areaIndex (1,4,8),true,(282083/1000000)⟩⟩, .regular ⟨.polynomial 77,[633, 60, 65, 624, 631, 2, 20],⟨areaIndex (0,2,4),true,(127603/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(127603/500000)⟩, ⟨areaIndex (1,4,8),true,(282083/1000000)⟩, ⟨areaIndex (0,4,8),true,(141113/500000)⟩,
   ⟨areaIndex (2,3,7),true,(246647/1000000)⟩, ⟨areaIndex (1,5,7),true,(277057/1000000)⟩, ⟨areaIndex (1,4,7),true,(124557/500000)⟩,
   ⟨areaIndex (0,2,9),true,(23481/250000)⟩, ⟨areaIndex (2,3,8),true,(33979/125000)⟩, ⟨areaIndex (3,4,8),true,(105253/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(22373/100000)⟩, ⟨areaIndex (1,2,7),true,(2227/12500)⟩, ⟨areaIndex (0,7,9),true,(4607/20000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 78,[634, 60, 55, 625, 631, 3, 21],⟨areaIndex (0,2,5),true,(234881/1000000)⟩⟩, .regular ⟨.polynomial 96,[17, 595, 614, 20, 23, 596, 582],⟨areaIndex (3,7,8),true,(583/6250)⟩⟩,
   .regular ⟨.polynomial 37,[635, 598, 31, 615, 634, 0, 586],⟨areaIndex (0,7,8),true,(99449/1000000)⟩⟩, .regular ⟨.polynomial 38,[607, 0, 626, 1, 31, 599, 593],⟨areaIndex (5,7,8),true,(98303/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[31, 609, 61, 2, 614, 0, 523],⟨areaIndex (7,8,9),true,(47991/500000)⟩⟩, .regular ⟨.polynomial 81,[57, 630, 26],⟨areaIndex (0,1,3),false,(270789/500000)⟩⟩,
   .regular ⟨.polynomial 40,[18, 3, 611],⟨areaIndex (0,2,8),true,(192501/500000)⟩⟩, .regular ⟨.polynomial 41,[632, 4, 5],⟨areaIndex (0,3,8),true,(285729/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[50, 19, 603],⟨areaIndex (0,4,9),true,(296679/500000)⟩⟩, .regular ⟨.polynomial 93,[48, 76, 54],⟨areaIndex (0,5,9),true,(3667/12500)⟩⟩,
   .regular ⟨.polynomial 90,[7, 21, 5],⟨areaIndex (0,8,9),true,(425781/1000000)⟩⟩, .regular ⟨.polynomial 94,[36, 12, 59],⟨areaIndex (1,2,4),true,(13691/62500)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(13691/62500)⟩, ⟨areaIndex (0,8,9),true,(425781/1000000)⟩, ⟨areaIndex (0,5,9),true,(3667/12500)⟩,
   ⟨areaIndex (0,4,9),true,(296679/500000)⟩, ⟨areaIndex (0,3,8),true,(285729/1000000)⟩, ⟨areaIndex (0,2,8),true,(192501/500000)⟩,
   ⟨areaIndex (0,1,3),false,(270789/500000)⟩, ⟨areaIndex (7,8,9),true,(47991/500000)⟩, ⟨areaIndex (5,7,8),true,(98303/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(99449/1000000)⟩, ⟨areaIndex (3,7,8),true,(583/6250)⟩, ⟨areaIndex (0,2,5),true,(234881/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 43,[22, 625, 617],⟨areaIndex (1,2,8),true,(1138/3125)⟩⟩, .regular ⟨.polynomial 44,[35, 14, 21],⟨areaIndex (1,3,4),true,(702237/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[36, 50, 614],⟨areaIndex (1,3,5),true,(723287/1000000)⟩⟩, .regular ⟨.polynomial 45,[31, 628, 13],⟨areaIndex (1,3,8),true,(314993/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[24, 14, 612],⟨areaIndex (3,4,7),true,(291533/1000000)⟩⟩, .regular ⟨.polynomial 49,[617, 15, 13],⟨areaIndex (3,5,7),true,(284583/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[51, 612, 63],⟨areaIndex (4,5,9),false,(139073/250000)⟩⟩, .regular ⟨.polynomial 51,[15, 612, 14],⟨areaIndex (5,8,9),true,(57457/200000)⟩⟩,
   .support 84 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [40, 1] ⟨areaIndex (2,5,9),true,(141543/1000000)⟩, .support 54 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [8, 58] ⟨areaIndex (1,2,3),true,(195503/1000000)⟩,
   .regular ⟨.polynomial 55,[0],⟨areaIndex (1,2,5),true,(195503/1000000)⟩⟩, .regular ⟨.polynomial 85,[37],⟨areaIndex (0,1,5),false,(68049/200000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,1,5),false,(68049/200000)⟩, ⟨areaIndex (1,2,5),true,(195503/1000000)⟩, ⟨areaIndex (1,2,3),true,(195503/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(141543/1000000)⟩, ⟨areaIndex (5,8,9),true,(57457/200000)⟩, ⟨areaIndex (4,5,9),false,(139073/250000)⟩,
   ⟨areaIndex (3,5,7),true,(284583/1000000)⟩, ⟨areaIndex (3,4,7),true,(291533/1000000)⟩, ⟨areaIndex (1,3,8),true,(314993/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(723287/1000000)⟩, ⟨areaIndex (1,3,4),true,(702237/1000000)⟩, ⟨areaIndex (1,2,8),true,(1138/3125)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[614, 7, 66, 649, 657, 10],⟨areaIndex (1,3,7),true,(128823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,1, true⟩,[614, 7, 66, 650, 19, 1],⟨areaIndex (0,1,7),false,(345203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[615, 626, 65, 18, 616, 649],⟨areaIndex (0,4,8),false,(90689/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[616, 627, 66, 19, 616],⟨areaIndex (0,5,8),false,(25073/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[617, 628, 67, 20, 660, 612, 642],⟨areaIndex (1,4,8),false,(23203/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[618, 629, 68, 21, 29, 609, 42],⟨areaIndex (2,4,8),false,(26667/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[619, 630, 69, 22, 45, 57],⟨areaIndex (3,8,9),true,(255443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,4,9, true⟩,[620, 631, 70, 23, 22, 608, 49],⟨areaIndex (4,8,9),false,(116217/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,5,9, true⟩,[621, 632, 71, 24, 22, 608],⟨areaIndex (5,8,9),false,(439027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[71, 28, 44, 30, 667, 20, 650],⟨areaIndex (1,2,7),true,(178339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[618, 17, 39, 9, 651, 644, 54],⟨areaIndex (2,7,9),true,(62147/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[72, 33, 648, 10, 667, 64, 37],⟨areaIndex (0,4,7),true,(27019/100000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(27019/100000)⟩, ⟨areaIndex (2,7,9),true,(62147/500000)⟩, ⟨areaIndex (1,2,7),true,(178339/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(439027/1000000)⟩, ⟨areaIndex (4,8,9),false,(116217/500000)⟩, ⟨areaIndex (3,8,9),true,(255443/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(26667/62500)⟩, ⟨areaIndex (1,4,8),false,(23203/50000)⟩, ⟨areaIndex (0,5,8),false,(25073/50000)⟩,
   ⟨areaIndex (0,4,8),false,(90689/200000)⟩, ⟨areaIndex (0,1,7),false,(345203/1000000)⟩, ⟨areaIndex (1,3,7),true,(128823/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[73, 34, 649, 11, 667, 64, 75],⟨areaIndex (0,5,7),true,(135651/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,5, false⟩,[72, 32, 46, 650, 651, 634, 55],⟨areaIndex (4,5,7),true,(61427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[618, 46, 645, 45, 37, 66, 661],⟨areaIndex (0,5,8),true,(153671/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[619, 47, 646, 46, 45, 627, 626],⟨areaIndex (0,8,9),false,(182947/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[620, 48, 647, 47, 18, 624],⟨areaIndex (1,3,8),false,(473623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[621, 49, 648, 48, 18, 26, 655],⟨areaIndex (1,5,8),true,(39453/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[622, 50, 649, 49, 659, 624, 623],⟨areaIndex (1,8,9),false,(712967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[623, 51, 650, 50, 621, 620],⟨areaIndex (3,8,9),false,(442123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[624, 52, 651, 51, 561, 562],⟨areaIndex (4,5,8),false,(209919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[15, 641, 650, 653, 562, 0],⟨areaIndex (4,5,7),false,(218361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[622, 26, 15, 646, 565, 656],⟨areaIndex (2,3,8),false,(478439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,4,8, false⟩,[14, 42, 640, 43, 2, 15],⟨areaIndex (4,7,8),false,(7131/40000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(7131/40000)⟩, ⟨areaIndex (2,3,8),false,(478439/1000000)⟩, ⟨areaIndex (4,5,7),false,(218361/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(209919/1000000)⟩, ⟨areaIndex (3,8,9),false,(442123/1000000)⟩, ⟨areaIndex (1,8,9),false,(712967/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(39453/125000)⟩, ⟨areaIndex (1,3,8),false,(473623/1000000)⟩, ⟨areaIndex (0,8,9),false,(182947/250000)⟩,
   ⟨areaIndex (0,5,8),true,(153671/500000)⟩, ⟨areaIndex (4,5,7),true,(61427/500000)⟩, ⟨areaIndex (0,5,7),true,(135651/500000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 58,[45, 644],⟨areaIndex (0,3,4),true,(699299/1000000)⟩⟩, .regular ⟨.polynomial 59,[46, 45],⟨areaIndex (0,3,5),true,(352301/500000)⟩⟩,
   .regular ⟨.polynomial 0,[48, 45],⟨areaIndex (3,5,9),true,(43507/62500)⟩⟩, .regular ⟨.polynomial 91,[15, 62, 646],⟨areaIndex (0,4,9),true,(29677/50000)⟩⟩,
   .regular ⟨.polynomial 61,[18, 665, 657],⟨areaIndex (1,2,8),true,(364339/1000000)⟩⟩, .regular ⟨.polynomial 97,[37, 54, 61],⟨areaIndex (1,3,4),true,(702329/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[38, 12, 654],⟨areaIndex (1,3,5),true,(723617/1000000)⟩⟩, .regular ⟨.polynomial 63,[30, 668, 53],⟨areaIndex (1,3,8),true,(315103/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[15, 669, 54],⟨areaIndex (1,3,7),false,(287343/1000000)⟩⟩, .regular ⟨.polynomial 64,[665, 22, 652],⟨areaIndex (2,4,9),true,(155147/500000)⟩⟩,
   .regular ⟨.polynomial 95,[66, 27, 652],⟨areaIndex (3,4,9),true,(7089/15625)⟩⟩, .regular ⟨.polynomial 66,[21, 654, 652],⟨areaIndex (4,5,9),true,(154427/500000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(154427/500000)⟩, ⟨areaIndex (3,4,9),true,(7089/15625)⟩, ⟨areaIndex (2,4,9),true,(155147/500000)⟩,
   ⟨areaIndex (1,3,7),false,(287343/1000000)⟩, ⟨areaIndex (1,3,8),true,(315103/1000000)⟩, ⟨areaIndex (1,3,5),true,(723617/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(702329/1000000)⟩, ⟨areaIndex (1,2,8),true,(364339/1000000)⟩, ⟨areaIndex (0,4,9),true,(29677/50000)⟩,
   ⟨areaIndex (3,5,9),true,(43507/62500)⟩, ⟨areaIndex (0,3,5),true,(352301/500000)⟩, ⟨areaIndex (0,3,4),true,(699299/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 86,[693, 672, 11, 38, 644],⟨areaIndex (0,2,3),true,(135059/500000)⟩⟩, .regular ⟨.polynomial 7,[694, 44, 686, 7, 651],⟨areaIndex (1,3,7),true,(64417/500000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 11, 12, 672, 581],⟨areaIndex (0,3,9),true,(279559/1000000)⟩⟩, .regular ⟨.polynomial 68,[653, 580, 63, 667, 675],⟨areaIndex (0,4,5),false,(3401/10000)⟩⟩,
   .regular ⟨.polynomial 87,[64, 4, 687, 6, 651],⟨areaIndex (2,4,5),true,(24467/200000)⟩⟩, .regular ⟨.polynomial 88,[29, 670, 62, 673, 17],⟨areaIndex (0,2,7),true,(48207/250000)⟩⟩,
   .regular ⟨.polynomial 70,[30, 659, 29, 661, 20],⟨areaIndex (0,7,9),true,(230621/1000000)⟩⟩, .regular ⟨.polynomial 71,[72, 672, 680, 675, 19],⟨areaIndex (1,2,7),true,(178469/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[73, 661, 72, 663, 22],⟨areaIndex (1,7,9),true,(7003/31250)⟩⟩, .regular ⟨.polynomial 89,[61, 666, 71, 669, 41],⟨areaIndex (3,4,8),true,(26333/250000)⟩⟩,
   .regular ⟨.polynomial 73,[17, 0, 14, 677, 41],⟨areaIndex (2,3,8),true,(136071/500000)⟩⟩, .regular ⟨.polynomial 92,[701, 13, 19, 688, 652],⟨areaIndex (0,2,9),true,(93987/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(93987/1000000)⟩, ⟨areaIndex (2,3,8),true,(136071/500000)⟩, ⟨areaIndex (3,4,8),true,(26333/250000)⟩,
   ⟨areaIndex (1,7,9),true,(7003/31250)⟩, ⟨areaIndex (1,2,7),true,(178469/1000000)⟩, ⟨areaIndex (0,7,9),true,(230621/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(48207/250000)⟩, ⟨areaIndex (2,4,5),true,(24467/200000)⟩, ⟨areaIndex (0,4,5),false,(3401/10000)⟩,
   ⟨areaIndex (0,3,9),true,(279559/1000000)⟩, ⟨areaIndex (1,3,7),true,(64417/500000)⟩, ⟨areaIndex (0,2,3),true,(135059/500000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 26,[684, 685, 2, 4, 679, 10, 25],⟨areaIndex (1,4,7),true,(249321/1000000)⟩⟩, .regular ⟨.polynomial 29,[673, 4, 53, 11, 22, 686, 29],⟨areaIndex (1,5,7),true,(138639/500000)⟩⟩,
   .regular ⟨.polynomial 32,[25, 679, 4, 8, 66, 682, 47],⟨areaIndex (2,3,7),true,(123409/500000)⟩⟩, .regular ⟨.polynomial 35,[75, 675, 682, 25, 68, 679, 594],⟨areaIndex (0,4,8),true,(56477/200000)⟩⟩,
   .regular ⟨.polynomial 36,[64, 676, 683, 21, 23, 680, 595],⟨areaIndex (1,4,8),true,(35301/125000)⟩⟩, .regular ⟨.polynomial 77,[711, 60, 65, 702, 709, 2, 20],⟨areaIndex (0,2,4),true,(64003/250000)⟩⟩,
   .regular ⟨.polynomial 78,[712, 60, 55, 703, 709, 3, 21],⟨areaIndex (0,2,5),true,(117633/500000)⟩⟩, .regular ⟨.polynomial 96,[17, 673, 692, 20, 23, 674, 660],⟨areaIndex (3,7,8),true,(46671/500000)⟩⟩,
   .regular ⟨.polynomial 37,[713, 676, 31, 693, 712, 0, 664],⟨areaIndex (0,7,8),true,(49729/500000)⟩⟩, .regular ⟨.polynomial 38,[685, 0, 704, 1, 31, 677, 671],⟨areaIndex (5,7,8),true,(98313/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[31, 687, 61, 2, 692, 0, 601],⟨areaIndex (7,8,9),true,(96023/1000000)⟩⟩, .regular ⟨.polynomial 81,[57, 708, 26],⟨areaIndex (0,1,3),false,(269773/500000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(269773/500000)⟩, ⟨areaIndex (7,8,9),true,(96023/1000000)⟩, ⟨areaIndex (5,7,8),true,(98313/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(49729/500000)⟩, ⟨areaIndex (3,7,8),true,(46671/500000)⟩, ⟨areaIndex (0,2,5),true,(117633/500000)⟩,
   ⟨areaIndex (0,2,4),true,(64003/250000)⟩, ⟨areaIndex (1,4,8),true,(35301/125000)⟩, ⟨areaIndex (0,4,8),true,(56477/200000)⟩,
   ⟨areaIndex (2,3,7),true,(123409/500000)⟩, ⟨areaIndex (1,5,7),true,(138639/500000)⟩, ⟨areaIndex (1,4,7),true,(249321/1000000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 41,[709, 3, 4],⟨areaIndex (0,3,8),true,(1429/5000)⟩⟩, .regular ⟨.polynomial 42,[49, 18, 680],⟨areaIndex (0,4,9),true,(593811/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[47, 75, 53],⟨areaIndex (0,5,9),true,(18381/62500)⟩⟩, .regular ⟨.polynomial 94,[34, 10, 57],⟨areaIndex (1,2,4),true,(8803/40000)⟩⟩,
   .regular ⟨.polynomial 43,[20, 701, 693],⟨areaIndex (1,2,8),true,(364469/1000000)⟩⟩, .regular ⟨.polynomial 44,[33, 12, 19],⟨areaIndex (1,3,4),true,(702843/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[34, 48, 690],⟨areaIndex (1,3,5),true,(723727/1000000)⟩⟩, .regular ⟨.polynomial 45,[29, 704, 11],⟨areaIndex (1,3,8),true,(39397/125000)⟩⟩,
   .regular ⟨.polynomial 48,[22, 12, 688],⟨areaIndex (3,4,7),true,(145837/500000)⟩⟩, .regular ⟨.polynomial 49,[693, 13, 11],⟨areaIndex (3,5,7),true,(56931/200000)⟩⟩,
   .regular ⟨.polynomial 83,[49, 688, 61],⟨areaIndex (4,5,9),false,(277973/500000)⟩⟩, .regular ⟨.polynomial 51,[13, 688, 12],⟨areaIndex (5,8,9),true,(35917/125000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(35917/125000)⟩, ⟨areaIndex (4,5,9),false,(277973/500000)⟩, ⟨areaIndex (3,5,7),true,(56931/200000)⟩,
   ⟨areaIndex (3,4,7),true,(145837/500000)⟩, ⟨areaIndex (1,3,8),true,(39397/125000)⟩, ⟨areaIndex (1,3,5),true,(723727/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(702843/1000000)⟩, ⟨areaIndex (1,2,8),true,(364469/1000000)⟩, ⟨areaIndex (1,2,4),true,(8803/40000)⟩,
   ⟨areaIndex (0,5,9),true,(18381/62500)⟩, ⟨areaIndex (0,4,9),true,(593811/1000000)⟩, ⟨areaIndex (0,3,8),true,(1429/5000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.support 84 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [38, 1] ⟨areaIndex (2,5,9),true,(28333/200000)⟩, .support 54 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [8, 56] ⟨areaIndex (1,2,3),true,(195729/1000000)⟩,
   .regular ⟨.polynomial 55,[0],⟨areaIndex (1,2,5),true,(195729/1000000)⟩⟩, .regular ⟨.polynomial 85,[35],⟨areaIndex (0,1,5),false,(3401/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[690, 7, 64, 725, 733, 10],⟨areaIndex (1,3,7),true,(25783/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,1, true⟩,[690, 7, 64, 726, 17, 1],⟨areaIndex (0,1,7),false,(343983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[691, 702, 63, 17, 692, 725],⟨areaIndex (0,4,8),false,(453369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[692, 703, 64, 18, 692],⟨areaIndex (0,5,8),false,(501389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[693, 704, 65, 19, 736, 688, 718],⟨areaIndex (1,4,8),false,(463979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[694, 705, 66, 20, 27, 685, 40],⟨areaIndex (2,4,8),false,(426383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[695, 706, 67, 21, 27, 625],⟨areaIndex (2,5,8),false,(122951/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[696, 707, 68, 22, 44, 56],⟨areaIndex (3,8,9),true,(255567/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(255567/1000000)⟩, ⟨areaIndex (2,5,8),false,(122951/250000)⟩, ⟨areaIndex (2,4,8),false,(426383/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(463979/1000000)⟩, ⟨areaIndex (0,5,8),false,(501389/1000000)⟩, ⟨areaIndex (0,4,8),false,(453369/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(343983/1000000)⟩, ⟨areaIndex (1,3,7),true,(25783/200000)⟩, ⟨areaIndex (0,1,5),false,(3401/10000)⟩,
   ⟨areaIndex (1,2,5),true,(195729/1000000)⟩, ⟨areaIndex (1,2,3),true,(195729/1000000)⟩, ⟨areaIndex (2,5,9),true,(28333/200000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,4,9, true⟩,[697, 708, 69, 23, 22, 685, 48],⟨areaIndex (4,8,9),false,(116151/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,5,9, true⟩,[698, 709, 70, 24, 22, 685],⟨areaIndex (5,8,9),false,(438883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[70, 27, 43, 29, 744, 21, 727],⟨areaIndex (1,2,7),true,(22319/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[695, 18, 38, 10, 728, 721, 53],⟨areaIndex (2,7,9),true,(124321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[696, 42, 35, 20, 729, 722, 54],⟨areaIndex (2,8,9),true,(21197/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[72, 33, 726, 12, 745, 64, 37],⟨areaIndex (0,4,7),true,(33791/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[73, 34, 727, 13, 745, 64, 75],⟨areaIndex (0,5,7),true,(135717/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,5, false⟩,[72, 32, 46, 728, 729, 712, 55],⟨areaIndex (4,5,7),true,(122861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[696, 46, 723, 45, 37, 66, 739],⟨areaIndex (0,5,8),true,(30741/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[697, 47, 724, 46, 45, 705, 704],⟨areaIndex (0,8,9),false,(182923/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[698, 48, 725, 47, 20, 702],⟨areaIndex (1,3,8),false,(59187/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[699, 49, 726, 48, 20, 28, 733],⟨areaIndex (1,5,8),true,(157901/500000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(157901/500000)⟩, ⟨areaIndex (1,3,8),false,(59187/125000)⟩, ⟨areaIndex (0,8,9),false,(182923/250000)⟩,
   ⟨areaIndex (0,5,8),true,(30741/100000)⟩, ⟨areaIndex (4,5,7),true,(122861/1000000)⟩, ⟨areaIndex (0,5,7),true,(135717/500000)⟩,
   ⟨areaIndex (0,4,7),true,(33791/125000)⟩, ⟨areaIndex (2,8,9),true,(21197/125000)⟩, ⟨areaIndex (2,7,9),true,(124321/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(22319/125000)⟩, ⟨areaIndex (5,8,9),false,(438883/1000000)⟩, ⟨areaIndex (4,8,9),false,(116151/500000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[700, 50, 727, 49, 637, 638],⟨areaIndex (4,5,8),false,(20981/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[15, 717, 726, 729, 638, 0],⟨areaIndex (4,5,7),false,(218277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[698, 26, 14, 722, 641, 732],⟨areaIndex (2,3,8),false,(478383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,4,8, false⟩,[13, 40, 716, 41, 2, 14],⟨areaIndex (4,7,8),false,(44539/250000)⟩⟩,
   .regular ⟨.polynomial 58,[43, 720],⟨areaIndex (0,3,4),true,(174827/250000)⟩⟩, .regular ⟨.polynomial 59,[44, 43],⟨areaIndex (0,3,5),true,(704621/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[46, 43],⟨areaIndex (3,5,9),true,(139243/200000)⟩⟩, .regular ⟨.polynomial 61,[16, 740, 732],⟨areaIndex (1,2,8),true,(45569/125000)⟩⟩,
   .regular ⟨.polynomial 97,[36, 51, 58],⟨areaIndex (1,3,4),true,(175729/250000)⟩⟩, .regular ⟨.polynomial 62,[37, 9, 729],⟨areaIndex (1,3,5),true,(361989/500000)⟩⟩,
   .regular ⟨.polynomial 63,[29, 743, 50],⟨areaIndex (1,3,8),true,(315257/1000000)⟩⟩, .regular ⟨.polynomial 63,[12, 744, 51],⟨areaIndex (1,3,7),false,(143577/500000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(143577/500000)⟩, ⟨areaIndex (1,3,8),true,(315257/1000000)⟩, ⟨areaIndex (1,3,5),true,(361989/500000)⟩,
   ⟨areaIndex (1,3,4),true,(175729/250000)⟩, ⟨areaIndex (1,2,8),true,(45569/125000)⟩, ⟨areaIndex (3,5,9),true,(139243/200000)⟩,
   ⟨areaIndex (0,3,5),true,(704621/1000000)⟩, ⟨areaIndex (0,3,4),true,(174827/250000)⟩, ⟨areaIndex (4,7,8),false,(44539/250000)⟩,
   ⟨areaIndex (2,3,8),false,(478383/1000000)⟩, ⟨areaIndex (4,5,7),false,(218277/1000000)⟩, ⟨areaIndex (4,5,8),false,(20981/100000)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.polynomial 64,[740, 20, 727],⟨areaIndex (2,4,9),true,(310321/1000000)⟩⟩, .regular ⟨.polynomial 95,[63, 25, 727],⟨areaIndex (3,4,9),true,(453899/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[18, 729, 727],⟨areaIndex (4,5,9),true,(308861/1000000)⟩⟩, .regular ⟨.polynomial 86,[768, 747, 10, 37, 719],⟨areaIndex (0,2,3),true,(270297/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[769, 43, 761, 7, 726],⟨areaIndex (1,3,7),true,(128923/1000000)⟩⟩, .regular ⟨.polynomial 10,[1, 10, 11, 747, 656],⟨areaIndex (0,3,9),true,(279729/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[53, 11, 0, 738, 727],⟨areaIndex (3,8,9),true,(255619/1000000)⟩⟩, .regular ⟨.polynomial 98,[723, 656, 51, 743, 751],⟨areaIndex (1,4,5),false,(91211/250000)⟩⟩,
   .regular ⟨.polynomial 88,[26, 745, 59, 748, 16],⟨areaIndex (0,2,7),true,(193033/1000000)⟩⟩, .regular ⟨.polynomial 70,[27, 734, 26, 736, 19],⟨areaIndex (0,7,9),true,(9233/40000)⟩⟩,
   .regular ⟨.polynomial 71,[69, 747, 755, 750, 18],⟨areaIndex (1,2,7),true,(22337/125000)⟩⟩, .regular ⟨.polynomial 72,[70, 736, 69, 738, 21],⟨areaIndex (1,7,9),true,(56091/250000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(56091/250000)⟩, ⟨areaIndex (1,2,7),true,(22337/125000)⟩, ⟨areaIndex (0,7,9),true,(9233/40000)⟩,
   ⟨areaIndex (0,2,7),true,(193033/1000000)⟩, ⟨areaIndex (1,4,5),false,(91211/250000)⟩, ⟨areaIndex (3,8,9),true,(255619/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(279729/1000000)⟩, ⟨areaIndex (1,3,7),true,(128923/1000000)⟩, ⟨areaIndex (0,2,3),true,(270297/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(308861/1000000)⟩, ⟨areaIndex (3,4,9),true,(453899/1000000)⟩, ⟨areaIndex (2,4,9),true,(310321/1000000)⟩] ++ state58

theorem steps59_checked : replay facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.polynomial 89,[59, 741, 68, 744, 40],⟨areaIndex (3,4,8),true,(105389/1000000)⟩⟩, .regular ⟨.polynomial 73,[17, 0, 14, 752, 40],⟨areaIndex (2,3,8),true,(2179/8000)⟩⟩,
   .regular ⟨.polynomial 26,[758, 759, 1, 3, 753, 9, 23],⟨areaIndex (1,4,7),true,(249473/1000000)⟩⟩, .regular ⟨.polynomial 32,[22, 752, 2, 6, 62, 755, 44],⟨areaIndex (2,3,7),true,(61737/250000)⟩⟩,
   .regular ⟨.polynomial 34,[54, 35, 741, 2, 21, 753, 41],⟨areaIndex (3,7,9),true,(28131/100000)⟩⟩, .regular ⟨.polynomial 36,[61, 749, 756, 19, 21, 753, 668],⟨areaIndex (1,4,8),true,(141323/500000)⟩⟩,
   .regular ⟨.polynomial 78,[784, 56, 51, 775, 781, 2, 18],⟨areaIndex (0,2,5),true,(235559/1000000)⟩⟩, .regular ⟨.polynomial 96,[14, 745, 764, 17, 20, 746, 732],⟨areaIndex (3,7,8),true,(23347/250000)⟩⟩,
   .regular ⟨.polynomial 37,[785, 748, 27, 765, 784, 0, 736],⟨areaIndex (0,7,8),true,(12433/125000)⟩⟩, .regular ⟨.polynomial 38,[757, 0, 776, 1, 27, 749, 743],⟨areaIndex (5,7,8),true,(98321/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[27, 759, 57, 2, 764, 0, 673],⟨areaIndex (7,8,9),true,(48027/500000)⟩⟩, .regular ⟨.polynomial 81,[53, 780, 23],⟨areaIndex (0,1,3),false,(538137/1000000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(538137/1000000)⟩, ⟨areaIndex (7,8,9),true,(48027/500000)⟩, ⟨areaIndex (5,7,8),true,(98321/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(12433/125000)⟩, ⟨areaIndex (3,7,8),true,(23347/250000)⟩, ⟨areaIndex (0,2,5),true,(235559/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(141323/500000)⟩, ⟨areaIndex (3,7,9),true,(28131/100000)⟩, ⟨areaIndex (2,3,7),true,(61737/250000)⟩,
   ⟨areaIndex (1,4,7),true,(249473/1000000)⟩, ⟨areaIndex (2,3,8),true,(2179/8000)⟩, ⟨areaIndex (3,4,8),true,(105389/1000000)⟩] ++ state59

theorem steps60_checked : replay facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.polynomial 41,[781, 3, 4],⟨areaIndex (0,3,8),true,(71463/250000)⟩⟩, .regular ⟨.polynomial 42,[43, 15, 752],⟨areaIndex (0,4,9),true,(594153/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[5, 16, 3],⟨areaIndex (0,8,9),true,(426343/1000000)⟩⟩, .regular ⟨.polynomial 43,[16, 772, 764],⟨areaIndex (1,2,8),true,(45587/125000)⟩⟩,
   .regular ⟨.polynomial 44,[29, 10, 15],⟨areaIndex (1,3,4),true,(175823/250000)⟩⟩, .regular ⟨.polynomial 45,[24, 774, 9],⟨areaIndex (1,3,8),true,(315311/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[15, 18, 757],⟨areaIndex (1,4,9),true,(566837/1000000)⟩⟩, .regular ⟨.polynomial 99,[776, 19, 8],⟨areaIndex (1,8,9),true,(206709/500000)⟩⟩,
   .regular ⟨.polynomial 48,[19, 12, 760],⟨areaIndex (3,4,7),true,(291777/1000000)⟩⟩, .regular ⟨.polynomial 100,[20, 26, 759],⟨areaIndex (3,4,9),true,(56751/125000)⟩⟩,
   .regular ⟨.polynomial 49,[766, 14, 12],⟨areaIndex (3,5,7),true,(284709/1000000)⟩⟩, .regular ⟨.polynomial 101,[743, 18, 760],⟨areaIndex (3,5,7),false,(4507/10000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(4507/10000)⟩, ⟨areaIndex (3,5,7),true,(284709/1000000)⟩, ⟨areaIndex (3,4,9),true,(56751/125000)⟩,
   ⟨areaIndex (3,4,7),true,(291777/1000000)⟩, ⟨areaIndex (1,8,9),true,(206709/500000)⟩, ⟨areaIndex (1,4,9),true,(566837/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(315311/1000000)⟩, ⟨areaIndex (1,3,4),true,(175823/250000)⟩, ⟨areaIndex (1,2,8),true,(45587/125000)⟩,
   ⟨areaIndex (0,8,9),true,(426343/1000000)⟩, ⟨areaIndex (0,4,9),true,(594153/1000000)⟩, ⟨areaIndex (0,3,8),true,(71463/250000)⟩] ++ state60

theorem steps61_checked : replay facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[758, 3, 54, 793, 801, 7],⟨areaIndex (1,3,7),true,(64491/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[758, 769, 52, 12, 31, 42],⟨areaIndex (3,8,9),true,(12783/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[52, 15, 28, 17, 804, 10, 787],⟨areaIndex (1,2,7),true,(178711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[755, 26, 21, 9, 788, 781, 38],⟨areaIndex (2,8,9),true,(169619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[53, 20, 785, 3, 803, 46, 55],⟨areaIndex (0,5,7),true,(54307/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[753, 28, 780, 27, 22, 47, 796],⟨areaIndex (0,5,8),true,(307461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,5, true⟩,[6, 20, 22, 774, 6],⟨areaIndex (3,5,8),false,(258991/1000000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(258991/1000000)⟩, ⟨areaIndex (0,5,8),true,(307461/1000000)⟩, ⟨areaIndex (0,5,7),true,(54307/200000)⟩,
   ⟨areaIndex (2,8,9),true,(169619/1000000)⟩, ⟨areaIndex (1,2,7),true,(178711/1000000)⟩, ⟨areaIndex (3,8,9),true,(12783/50000)⟩,
   ⟨areaIndex (1,3,7),true,(64491/500000)⟩] ++ state61

theorem steps62_checked : replay facts clauses state61 steps62 = some state62 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),false,(538137/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(174827/250000)⟩, ⟨areaIndex (0,3,5),true,(704621/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(71463/250000)⟩, ⟨areaIndex (0,3,9),true,(279729/1000000)⟩, ⟨areaIndex (0,4,9),true,(594153/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(54307/200000)⟩, ⟨areaIndex (0,5,8),true,(307461/1000000)⟩, ⟨areaIndex (0,8,9),true,(426343/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(48513/62500)⟩, ⟨areaIndex (1,2,7),true,(178711/1000000)⟩, ⟨areaIndex (1,2,8),true,(45587/125000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(175823/250000)⟩, ⟨areaIndex (1,3,8),true,(315311/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(91211/250000)⟩, ⟨areaIndex (1,4,7),true,(249473/1000000)⟩, ⟨areaIndex (1,4,8),true,(141323/500000)⟩,
   ⟨areaIndex (1,4,9),true,(566837/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(206709/500000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(310321/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(169619/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(291777/1000000)⟩, ⟨areaIndex (3,4,8),true,(105389/1000000)⟩, ⟨areaIndex (3,4,9),true,(56751/125000)⟩,
   ⟨areaIndex (3,5,7),true,(284709/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(258991/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(139243/200000)⟩, ⟨areaIndex (3,7,9),true,(28131/100000)⟩, ⟨areaIndex (3,8,9),true,(12783/50000)⟩,
   ⟨areaIndex (4,5,9),true,(308861/1000000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩]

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
  have hb58 := replay_sound hs hx hr hb57 steps57_checked
  have hb59 := replay_sound hs hx hr hb58 steps58_checked
  have hb60 := replay_sound hs hx hr hb59 steps59_checked
  have hb61 := replay_sound hs hx hr hb60 steps60_checked
  have hb62 := replay_sound hs hx hr hb61 steps61_checked
  have hb63 := replay_sound hs hx hr hb62 steps62_checked
  have hsub : exported.all (state62.contains) = true := by decide +kernel
  intro e he
  exact hb63 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RpmpmmStage0
