module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rmmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(168467/200000)), ((105659/1000000),(589857/1000000)), ((93/250),(881867/1000000)), ((88717/200000),(907/1000)), ((105659/1000000),(881867/1000000)), ((88717/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(322787/500000)), ((119811/1000000),(9507/12500)), ((90037/500000),(907/1000)), ((4883/40000),(781161/1000000)), ((557493/1000000),(1)), ((119813/1000000),(595043/1000000))]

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
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) false, Bracket.fact (0,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (1,3,8) false, Bracket.fact (2,4,7) false, Bracket.fact (0,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (4,8,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true,
   Bracket.fact (1,4,7) false, Bracket.fact (2,4,8) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(828340151/1000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,4,9),false,(786484347663/1000000000000)⟩,
   ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩, ⟨areaIndex (1,4,9),false,(894341/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (1,2,4),false,(48513/62500)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787187/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,3),false,(179872185911/200000000000)⟩, ⟨areaIndex (0,1,9),false,(204051593643/250000000000)⟩, ⟨areaIndex (0,1,8),false,(378767130667/500000000000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(105659/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(105659/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(88717/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(29530330753/200000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (828340151/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (786484347663/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (869571287/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787187/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179872185911/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (204051593643/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (378767130667/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (88717/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (29530330753/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,4,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨7,0,2,3,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 8 2 3 4 5

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 9 2 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 9 2 3 4 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 5 0 2 3 4

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 4 0 3 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 4 1 3 7 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 4 7 0 2 3 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 4 9 1 2 3 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 8 0 2 3 4

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 7 9 0 2 3 4

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 7 9 0 2 3 5

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 8 9 0 2 3 4

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 8 9 2 3 4 5

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,2,7,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (1,2,3,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,4,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,4,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,5,7,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (3,4,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (3,5,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def terms31 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((-1),[(3,7,8)]), ((-1),[(4,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 4 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,1,8) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,3,9) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (1,2,3) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,3,5) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,5,8) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (1,5,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (2,3,4) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,4,8) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (2,4,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (2,5,8) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (2,5,9) 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (3,5,9) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨2,1,3,5,8⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨5,0,1,4,8⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 0 7 2 3 4 5

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 2 3 0 4 5 9

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 2 3 0 4 7 9

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 2 3 1 5 8 9

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 2 4 0 1 7 8

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 2 5 1 3 7 9

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 4 7 1 2 3 5

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 4 8 0 2 3 5

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 4 9 2 3 7 8

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 7 8 0 2 3 5

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (0,1,7,8)

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (1,3,8,9)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (1,4,7,8)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (1,5,7,8)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (2,3,7,8)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (3,4,9) 8

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨4,3,5,7,9⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 2 3 4 5 8 9

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .six 2 4 0 3 7 8

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .six 4 8 0 3 7 9

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .six 5 7 1 2 3 8

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .six 5 8 0 3 7 9

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .six 7 8 0 1 4 5

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (2,3,5,7)

def clause88 : Clause := [(relation88.index facts true).getD []]

def terms89 : SignedPoly := [((1),[(0,4,7),(0,4,8)]), ((1023/1000),[(0,4,7)]), ((1023/1000),[(0,7,8)])]

def clause89 : Clause := [(terms89.index facts).getD []]

theorem clause89_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause89).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms89 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 7) (c := 9) (d := 8) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms89,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms90 : SignedPoly := [((1),[(0,4,8),(0,4,7)]), ((1023/1000),[(0,4,8)]), ((1023/1000),[(4,7,8)])]

def clause90 : Clause := [(terms90.index facts).getD []]

theorem clause90_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause90).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms90 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 8) (c := 9) (d := 7) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms90,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms91 : SignedPoly := [((1),[(0,5,7),(0,5,8)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,7,8)])]

def clause91 : Clause := [(terms91.index facts).getD []]

theorem clause91_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause91).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms91 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 7) (c := 9) (d := 8) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms91,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms92 : SignedPoly := [((1),[(0,5,8),(0,5,7)]), ((1023/1000),[(0,5,8)]), ((1023/1000),[(5,7,8)])]

def clause92 : Clause := [(terms92.index facts).getD []]

theorem clause92_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause92).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms92 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 8) (c := 9) (d := 7) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms92,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation93 : Relation := .fan (1,3,4) 7

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .fan (1,4,8) 7

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .fan (2,3,4) 7

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .fan (2,3,5) 7

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .plucker ⟨5,0,1,4,7⟩

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .plucker ⟨5,1,2,3,4⟩

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .plucker ⟨7,0,2,5,8⟩

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .plucker ⟨7,0,3,4,8⟩

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .plucker ⟨7,0,4,5,8⟩

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .plucker ⟨7,3,4,5,9⟩

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .plucker ⟨7,3,4,8,9⟩

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .plucker ⟨8,0,2,5,7⟩

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause111 : Clause := [(relation111.index facts false).getD []]

def relation112 : Relation := .plucker ⟨8,0,5,7,9⟩

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .plucker ⟨8,4,5,7,9⟩

def clause113 : Clause := [(relation113.index facts false).getD []]

def relation114 : Relation := .six 0 3 5 7 8 9

def clause114 : Clause := [(relation114.index facts false).getD []]

def relation115 : Relation := .six 0 4 3 5 7 8

def clause115 : Clause := [(relation115.index facts false).getD []]

def relation116 : Relation := .six 0 4 5 7 8 9

def clause116 : Clause := [(relation116.index facts false).getD []]

def relation117 : Relation := .six 0 5 2 3 4 7

def clause117 : Clause := [(relation117.index facts false).getD []]

def relation118 : Relation := .six 0 8 2 3 4 7

def clause118 : Clause := [(relation118.index facts true).getD []]

def relation119 : Relation := .six 0 8 2 3 5 7

def clause119 : Clause := [(relation119.index facts true).getD []]

def relation120 : Relation := .six 0 9 3 4 7 8

def clause120 : Clause := [(relation120.index facts false).getD []]

def relation121 : Relation := .six 1 4 0 2 3 9

def clause121 : Clause := [(relation121.index facts false).getD []]

def relation122 : Relation := .six 2 8 0 3 4 5

def clause122 : Clause := [(relation122.index facts true).getD []]

def relation123 : Relation := .six 3 7 0 2 4 5

def clause123 : Clause := [(relation123.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   clause89_holds S hs,
   clause90_holds S hs,
   clause91_holds S hs,
   clause92_holds S hs,
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 55, 32],⟨areaIndex (0,3,7),false,(527361/1000000)⟩⟩, .regular ⟨.polynomial 1,[64, 35, 58, 45, 13],⟨areaIndex (1,2,4),true,(1837/15625)⟩⟩,
   .regular ⟨.polynomial 2,[65, 35, 58, 46, 14],⟨areaIndex (1,2,5),true,(50307/500000)⟩⟩, .regular ⟨.polynomial 3,[61, 31, 60, 35, 7],⟨areaIndex (0,2,7),true,(30399/250000)⟩⟩,
   .regular ⟨.polynomial 4,[37, 32, 36, 33, 8],⟨areaIndex (2,5,7),true,(108123/1000000)⟩⟩, .regular ⟨.polynomial 5,[67, 36, 63, 45, 14],⟨areaIndex (0,3,8),true,(130387/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[64, 30, 58, 40, 9],⟨areaIndex (0,3,4),true,(133709/1000000)⟩⟩, .regular ⟨.polynomial 7,[51, 31, 49, 41, 10],⟨areaIndex (1,3,4),true,(86439/250000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 39, 48, 42, 17],⟨areaIndex (3,4,8),true,(139333/1000000)⟩⟩, .regular ⟨.polynomial 9,[51, 40, 49, 42, 18],⟨areaIndex (3,5,8),true,(76221/500000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 32, 55, 42, 9],⟨areaIndex (2,7,9),true,(113531/1000000)⟩⟩, .regular ⟨.polynomial 11,[45, 59, 35, 65, 40, 5, 14],⟨areaIndex (0,4,8),true,(108001/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(108001/1000000)⟩, ⟨areaIndex (2,7,9),true,(113531/1000000)⟩, ⟨areaIndex (3,5,8),true,(76221/500000)⟩,
   ⟨areaIndex (3,4,8),true,(139333/1000000)⟩, ⟨areaIndex (1,3,4),true,(86439/250000)⟩, ⟨areaIndex (0,3,4),true,(133709/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(130387/1000000)⟩, ⟨areaIndex (2,5,7),true,(108123/1000000)⟩, ⟨areaIndex (0,2,7),true,(30399/250000)⟩,
   ⟨areaIndex (1,2,5),true,(50307/500000)⟩, ⟨areaIndex (1,2,4),true,(1837/15625)⟩, ⟨areaIndex (0,3,7),false,(527361/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[46, 59, 36, 65, 41, 63, 15],⟨areaIndex (0,4,9),true,(124267/1000000)⟩⟩, .regular ⟨.polynomial 13,[47, 58, 41, 64, 45, 0, 24],⟨areaIndex (3,4,7),true,(36069/200000)⟩⟩,
   .regular ⟨.polynomial 14,[72, 52, 48, 75, 7, 11, 20],⟨areaIndex (0,2,4),true,(19103/125000)⟩⟩, .regular ⟨.polynomial 15,[37, 0, 60, 49, 66, 43, 17],⟨areaIndex (0,3,7),true,(42317/250000)⟩⟩,
   .regular ⟨.polynomial 16,[57, 43, 38, 14, 55, 44, 20],⟨areaIndex (1,7,9),true,(97399/1000000)⟩⟩, .regular ⟨.polynomial 17,[75, 37, 69, 45, 73, 3, 20],⟨areaIndex (0,4,7),true,(46593/500000)⟩⟩,
   .regular ⟨.polynomial 18,[62, 36, 49, 54, 58, 45, 19],⟨areaIndex (1,2,8),true,(56081/500000)⟩⟩, .regular ⟨.polynomial 19,[53, 65, 12, 45, 4, 42, 31],⟨areaIndex (4,7,8),true,(101393/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[54, 65, 13, 9, 5, 42, 32],⟨areaIndex (4,7,9),true,(34013/250000)⟩⟩, .regular ⟨.polynomial 21,[54, 66, 73, 10, 77, 43, 33],⟨areaIndex (5,7,9),true,(56177/500000)⟩⟩,
   .regular ⟨.polynomial 22,[80, 40, 15, 47, 7, 43, 26],⟨areaIndex (0,8,9),true,(104867/1000000)⟩⟩, .regular ⟨.polynomial 23,[47, 48, 52, 44, 56, 41, 27],⟨areaIndex (5,8,9),true,(95469/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(95469/1000000)⟩, ⟨areaIndex (0,8,9),true,(104867/1000000)⟩, ⟨areaIndex (5,7,9),true,(56177/500000)⟩,
   ⟨areaIndex (4,7,9),true,(34013/250000)⟩, ⟨areaIndex (4,7,8),true,(101393/1000000)⟩, ⟨areaIndex (1,2,8),true,(56081/500000)⟩,
   ⟨areaIndex (0,4,7),true,(46593/500000)⟩, ⟨areaIndex (1,7,9),true,(97399/1000000)⟩, ⟨areaIndex (0,3,7),true,(42317/250000)⟩,
   ⟨areaIndex (0,2,4),true,(19103/125000)⟩, ⟨areaIndex (3,4,7),true,(36069/200000)⟩, ⟨areaIndex (0,4,9),true,(124267/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[20, 69, 13],⟨areaIndex (0,2,9),true,(328127/1000000)⟩⟩, .regular ⟨.polynomial 25,[6, 65, 56],⟨areaIndex (1,2,3),true,(149081/500000)⟩⟩,
   .regular ⟨.polynomial 26,[54, 52, 6],⟨areaIndex (2,4,8),true,(287393/1000000)⟩⟩, .regular ⟨.polynomial 27,[55, 16, 6],⟨areaIndex (2,4,9),true,(342583/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[23, 54, 45],⟨areaIndex (2,5,8),true,(294123/1000000)⟩⟩, .regular ⟨.polynomial 29,[20, 50, 47],⟨areaIndex (3,4,9),true,(325333/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[20, 51, 6],⟨areaIndex (3,5,9),true,(340911/1000000)⟩⟩, .regular ⟨.polynomial 31,[5],⟨areaIndex (1,2,5),true,(149081/500000)⟩⟩,
   .regular ⟨.polynomial 32,[56],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 33,[67],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[49, 75, 18, 94, 84, 72, 58],⟨areaIndex (4,5,7),true,(95433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[49, 70, 81, 95, 10, 78, 60],⟨areaIndex (2,7,9),true,(24373/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(24373/200000)⟩, ⟨areaIndex (4,5,7),true,(95433/1000000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(149081/500000)⟩, ⟨areaIndex (3,5,9),true,(340911/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(325333/1000000)⟩, ⟨areaIndex (2,5,8),true,(294123/1000000)⟩, ⟨areaIndex (2,4,9),true,(342583/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(287393/1000000)⟩, ⟨areaIndex (1,2,3),true,(149081/500000)⟩, ⟨areaIndex (0,2,9),true,(328127/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[47, 0, 81, 32, 29, 70, 6],⟨areaIndex (3,4,7),true,(48473/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[48, 1, 82, 33, 89, 70, 6],⟨areaIndex (3,5,7),true,(108487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, true⟩,[49, 2, 83, 34, 26, 11, 56],⟨areaIndex (4,7,8),true,(121683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[50, 3, 84, 35, 87, 10, 15],⟨areaIndex (5,7,8),true,(1881/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[50, 61, 17, 34, 103, 14, 83],⟨areaIndex (1,2,8),true,(120331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,1,4, false⟩,[50, 72, 81, 0, 49, 48],⟨areaIndex (1,4,8),false,(94833/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[51, 73, 82, 1, 10, 9],⟨areaIndex (2,5,8),false,(623959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,4,5, false⟩,[52, 74, 83, 2, 81, 72, 67],⟨areaIndex (4,5,8),true,(12049/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[2, 5, 79, 81, 87, 16, 69],⟨areaIndex (2,7,9),true,(61797/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[49, 8, 73, 77, 57, 38],⟨areaIndex (0,3,7),false,(471717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[50, 9, 74, 78, 14, 88, 84],⟨areaIndex (1,5,7),true,(195453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[51, 10, 75, 79, 51],⟨areaIndex (2,3,7),false,(534207/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(534207/1000000)⟩, ⟨areaIndex (1,5,7),true,(195453/1000000)⟩, ⟨areaIndex (0,3,7),false,(471717/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(61797/500000)⟩, ⟨areaIndex (4,5,8),true,(12049/125000)⟩, ⟨areaIndex (2,5,8),false,(623959/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(94833/125000)⟩, ⟨areaIndex (1,2,8),true,(120331/1000000)⟩, ⟨areaIndex (5,7,8),true,(1881/15625)⟩,
   ⟨areaIndex (4,7,8),true,(121683/1000000)⟩, ⟨areaIndex (3,5,7),true,(108487/500000)⟩, ⟨areaIndex (3,4,7),true,(48473/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,7), 8,0,3, true⟩,[0, 71, 74, 79, 106, 32],⟨areaIndex (0,3,8),true,(75143/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,3,4, false⟩,[1, 72, 75, 80, 83, 12],⟨areaIndex (3,4,8),true,(163011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,3,5, false⟩,[2, 73, 76, 81, 83, 12],⟨areaIndex (3,5,8),true,(158591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 11, 77, 46, 114, 112, 110],⟨areaIndex (0,1,7),true,(125231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[53, 70, 73, 2, 36, 34, 97],⟨areaIndex (0,7,8),true,(20649/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[53, 29, 74, 2, 27, 21, 96],⟨areaIndex (1,2,8),true,(139679/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[1, 77],⟨areaIndex (0,2,3),true,(140619/200000)⟩⟩, .regular ⟨.polynomial 35,[78, 16],⟨areaIndex (2,3,4),true,(721533/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[79, 16],⟨areaIndex (2,3,5),true,(360117/500000)⟩⟩, .regular ⟨.polynomial 37,[5, 4, 92],⟨areaIndex (0,1,8),true,(80369/250000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 35, 79],⟨areaIndex (0,3,9),true,(348153/1000000)⟩⟩, .regular ⟨.polynomial 39,[5, 99, 90],⟨areaIndex (1,2,3),true,(325679/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(325679/1000000)⟩, ⟨areaIndex (0,3,9),true,(348153/1000000)⟩, ⟨areaIndex (0,1,8),true,(80369/250000)⟩,
   ⟨areaIndex (2,3,5),true,(360117/500000)⟩, ⟨areaIndex (2,3,4),true,(721533/1000000)⟩, ⟨areaIndex (0,2,3),true,(140619/200000)⟩,
   ⟨areaIndex (1,2,8),true,(139679/1000000)⟩, ⟨areaIndex (0,7,8),true,(20649/200000)⟩, ⟨areaIndex (0,1,7),true,(125231/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(158591/1000000)⟩, ⟨areaIndex (3,4,8),true,(163011/1000000)⟩, ⟨areaIndex (0,3,8),true,(75143/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[101, 13, 22],⟨areaIndex (1,3,5),true,(505427/1000000)⟩⟩, .regular ⟨.polynomial 41,[14, 96, 21],⟨areaIndex (1,5,8),true,(408837/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[15, 45, 40],⟨areaIndex (1,5,9),true,(202603/500000)⟩⟩, .regular ⟨.polynomial 43,[67, 94, 13],⟨areaIndex (2,4,8),false,(613561/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[92, 90, 25],⟨areaIndex (2,4,8),true,(307683/1000000)⟩⟩, .regular ⟨.polynomial 45,[93, 20, 44],⟨areaIndex (2,4,9),true,(176323/500000)⟩⟩,
   .regular ⟨.polynomial 46,[61, 92, 26],⟨areaIndex (2,5,8),true,(321507/1000000)⟩⟩, .regular ⟨.polynomial 47,[62, 22, 45],⟨areaIndex (2,5,9),true,(344071/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[17, 89, 44],⟨areaIndex (3,5,9),true,(17353/50000)⟩⟩, .regular ⟨.polynomial 49,[14, 98, 125, 13, 36],⟨areaIndex (0,2,4),true,(9743/62500)⟩⟩,
   .regular ⟨.polynomial 3,[15, 98, 0, 102, 74],⟨areaIndex (0,2,7),true,(125211/1000000)⟩⟩, .regular ⟨.polynomial 50,[11, 100, 39, 15, 38],⟨areaIndex (1,2,4),true,(275131/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(275131/1000000)⟩, ⟨areaIndex (0,2,7),true,(125211/1000000)⟩, ⟨areaIndex (0,2,4),true,(9743/62500)⟩,
   ⟨areaIndex (3,5,9),true,(17353/50000)⟩, ⟨areaIndex (2,5,9),true,(344071/1000000)⟩, ⟨areaIndex (2,5,8),true,(321507/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(176323/500000)⟩, ⟨areaIndex (2,4,8),true,(307683/1000000)⟩, ⟨areaIndex (2,4,8),false,(613561/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(202603/500000)⟩, ⟨areaIndex (1,5,8),true,(408837/1000000)⟩, ⟨areaIndex (1,3,5),true,(505427/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 51,[12, 5, 40, 103, 39],⟨areaIndex (1,2,8),true,(4563/31250)⟩⟩, .regular ⟨.polynomial 4,[16, 101, 105, 102, 77],⟨areaIndex (2,5,7),true,(6933/62500)⟩⟩,
   .regular ⟨.polynomial 9,[13, 105, 114, 17, 83],⟨areaIndex (3,5,8),true,(32849/200000)⟩⟩, .regular ⟨.polynomial 52,[19, 98, 106, 38, 27],⟨areaIndex (3,4,8),true,(41951/250000)⟩⟩,
   .regular ⟨.polynomial 53,[6, 100, 126, 20, 42],⟨areaIndex (0,3,4),true,(266667/1000000)⟩⟩, .regular ⟨.polynomial 54,[5, 101, 115, 21, 84],⟨areaIndex (2,4,5),true,(113853/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[85, 44, 6, 102, 22],⟨areaIndex (1,4,5),false,(171913/500000)⟩⟩, .regular ⟨.polynomial 55,[140, 1, 129, 47, 0],⟨areaIndex (0,2,5),true,(27861/250000)⟩⟩,
   .regular ⟨.polynomial 56,[141, 36, 130, 18, 1],⟨areaIndex (0,5,8),true,(136657/1000000)⟩⟩, .regular ⟨.polynomial 57,[1, 105, 131, 24, 47],⟨areaIndex (0,3,5),true,(63191/250000)⟩⟩,
   .regular ⟨.polynomial 58,[2, 13, 0, 14, 49],⟨areaIndex (0,5,9),true,(138529/1000000)⟩⟩, .regular ⟨.polynomial 10,[12, 105, 128, 115, 37],⟨areaIndex (2,7,9),true,(64531/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(64531/500000)⟩, ⟨areaIndex (0,5,9),true,(138529/1000000)⟩, ⟨areaIndex (0,3,5),true,(63191/250000)⟩,
   ⟨areaIndex (0,5,8),true,(136657/1000000)⟩, ⟨areaIndex (0,2,5),true,(27861/250000)⟩, ⟨areaIndex (1,4,5),false,(171913/500000)⟩,
   ⟨areaIndex (2,4,5),true,(113853/1000000)⟩, ⟨areaIndex (0,3,4),true,(266667/1000000)⟩, ⟨areaIndex (3,4,8),true,(41951/250000)⟩,
   ⟨areaIndex (3,5,8),true,(32849/200000)⟩, ⟨areaIndex (2,5,7),true,(6933/62500)⟩, ⟨areaIndex (1,2,8),true,(4563/31250)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 59,[28, 133, 108, 13, 6, 68, 51],⟨areaIndex (0,4,7),true,(108069/1000000)⟩⟩, .regular ⟨.polynomial 14,[30, 123, 29, 146, 8, 53, 91],⟨areaIndex (0,2,4),true,(223093/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[136, 116, 105, 31, 3, 30, 53],⟨areaIndex (0,4,9),true,(19183/100000)⟩⟩, .regular ⟨.polynomial 61,[2, 117, 132, 31, 0, 119, 99],⟨areaIndex (4,7,9),true,(9081/62500)⟩⟩,
   .regular ⟨.polynomial 62,[26, 118, 64, 28, 25, 119, 55],⟨areaIndex (1,8,9),true,(29437/250000)⟩⟩, .regular ⟨.polynomial 63,[124, 3, 36, 17, 31, 117, 25],⟨areaIndex (0,1,7),true,(128839/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[112, 4, 135, 34, 31, 118, 92],⟨areaIndex (0,3,7),true,(51407/250000)⟩⟩, .regular ⟨.polynomial 64,[132, 23, 113, 59, 130, 17, 58],⟨areaIndex (1,7,9),true,(80559/500000)⟩⟩,
   .regular ⟨.polynomial 17,[37, 57, 10, 120, 12, 55, 59],⟨areaIndex (0,4,7),true,(5187/40000)⟩⟩, .regular ⟨.polynomial 65,[33, 58, 32, 121, 61, 56, 60],⟨areaIndex (1,4,7),true,(33153/200000)⟩⟩,
   .regular ⟨.polynomial 66,[39, 50, 12, 29, 14, 18, 61],⟨areaIndex (0,4,8),true,(36217/200000)⟩⟩, .regular ⟨.polynomial 67,[127, 113, 118, 29, 126, 7, 96],⟨areaIndex (2,7,8),true,(52057/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(52057/500000)⟩, ⟨areaIndex (0,4,8),true,(36217/200000)⟩, ⟨areaIndex (1,4,7),true,(33153/200000)⟩,
   ⟨areaIndex (0,4,7),true,(5187/40000)⟩, ⟨areaIndex (1,7,9),true,(80559/500000)⟩, ⟨areaIndex (0,3,7),true,(51407/250000)⟩,
   ⟨areaIndex (0,1,7),true,(128839/1000000)⟩, ⟨areaIndex (1,8,9),true,(29437/250000)⟩, ⟨areaIndex (4,7,9),true,(9081/62500)⟩,
   ⟨areaIndex (0,4,9),true,(19183/100000)⟩, ⟨areaIndex (0,2,4),true,(223093/1000000)⟩, ⟨areaIndex (0,4,7),true,(108069/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 19,[40, 43, 19, 0, 10, 119, 108],⟨areaIndex (4,7,8),true,(13677/100000)⟩⟩, .regular ⟨.polynomial 68,[40, 44, 15, 1, 17, 120, 109],⟨areaIndex (5,7,8),true,(61733/500000)⟩⟩,
   .regular ⟨.polynomial 20,[42, 143, 21, 14, 12, 120, 110],⟨areaIndex (4,7,9),true,(182087/1000000)⟩⟩, .regular ⟨.polynomial 21,[42, 144, 17, 15, 19, 121, 111],⟨areaIndex (5,7,9),true,(145321/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[45, 118, 23, 125, 14, 121, 104],⟨areaIndex (0,8,9),true,(63787/500000)⟩⟩, .regular ⟨.polynomial 23,[125, 126, 23, 122, 44, 119, 105],⟨areaIndex (5,8,9),true,(99151/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[12, 49, 137],⟨areaIndex (0,1,8),true,(81271/250000)⟩⟩, .regular ⟨.polynomial 25,[30, 143, 134],⟨areaIndex (1,2,3),true,(20751/62500)⟩⟩,
   .regular ⟨.polynomial 70,[144, 15, 125],⟨areaIndex (1,3,9),true,(75937/250000)⟩⟩, .regular ⟨.polynomial 71,[11, 140, 8],⟨areaIndex (1,4,8),true,(79107/200000)⟩⟩,
   .regular ⟨.polynomial 72,[59, 141, 8],⟨areaIndex (1,5,8),true,(411919/1000000)⟩⟩, .regular ⟨.polynomial 73,[138, 11, 130],⟨areaIndex (2,3,7),true,(145057/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(145057/500000)⟩, ⟨areaIndex (1,5,8),true,(411919/1000000)⟩, ⟨areaIndex (1,4,8),true,(79107/200000)⟩,
   ⟨areaIndex (1,3,9),true,(75937/250000)⟩, ⟨areaIndex (1,2,3),true,(20751/62500)⟩, ⟨areaIndex (0,1,8),true,(81271/250000)⟩,
   ⟨areaIndex (5,8,9),true,(99151/1000000)⟩, ⟨areaIndex (0,8,9),true,(63787/500000)⟩, ⟨areaIndex (5,7,9),true,(145321/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(182087/1000000)⟩, ⟨areaIndex (5,7,8),true,(61733/500000)⟩, ⟨areaIndex (4,7,8),true,(13677/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 27,[136, 24, 9],⟨areaIndex (2,4,9),true,(404149/1000000)⟩⟩, .regular ⟨.polynomial 28,[35, 13, 11],⟨areaIndex (2,5,8),true,(84627/250000)⟩⟩,
   .regular ⟨.polynomial 29,[34, 131, 128],⟨areaIndex (3,4,9),true,(88451/250000)⟩⟩, .regular ⟨.polynomial 30,[36, 132, 9],⟨areaIndex (3,5,9),true,(89099/250000)⟩⟩,
   .regular ⟨.polynomial 31,[8],⟨areaIndex (1,2,5),true,(20751/62500)⟩⟩, .regular ⟨.polynomial 33,[57],⟨areaIndex (2,4,5),false,(278467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[127, 22, 159, 24, 19, 8, 132],⟨areaIndex (4,7,8),true,(144859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[128, 23, 160, 25, 34, 8, 13],⟨areaIndex (5,7,8),true,(142191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[128, 8, 25, 45, 166, 38, 140],⟨areaIndex (4,5,7),true,(97767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[128, 33, 162, 46, 40, 61, 6],⟨areaIndex (3,4,7),true,(171671/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[129, 34, 163, 47, 36, 61, 6],⟨areaIndex (3,5,7),true,(41763/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[126, 1, 25, 160, 180, 37, 169],⟨areaIndex (0,5,7),true,(30653/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(30653/250000)⟩, ⟨areaIndex (3,5,7),true,(41763/125000)⟩, ⟨areaIndex (3,4,7),true,(171671/500000)⟩,
   ⟨areaIndex (4,5,7),true,(97767/1000000)⟩, ⟨areaIndex (5,7,8),true,(142191/1000000)⟩, ⟨areaIndex (4,7,8),true,(144859/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(278467/1000000)⟩, ⟨areaIndex (1,2,5),true,(20751/62500)⟩, ⟨areaIndex (3,5,9),true,(89099/250000)⟩,
   ⟨areaIndex (3,4,9),true,(88451/250000)⟩, ⟨areaIndex (2,5,8),true,(84627/250000)⟩, ⟨areaIndex (2,4,9),true,(404149/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[124, 2, 148, 12, 65, 34],⟨areaIndex (0,2,7),true,(1197/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[125, 3, 149, 13, 133, 44],⟨areaIndex (0,3,7),false,(82831/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[126, 4, 150, 14, 9, 61, 160],⟨areaIndex (1,5,7),true,(59447/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[127, 5, 151, 15, 127],⟨areaIndex (2,3,7),false,(43323/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[128, 6, 152, 16, 67, 46],⟨areaIndex (2,5,7),true,(115013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[129, 7, 153, 17, 155, 16],⟨areaIndex (2,7,9),true,(72391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[130, 8, 154, 18, 130],⟨areaIndex (3,4,7),false,(243229/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[131, 9, 155, 19, 94, 151],⟨areaIndex (3,5,7),false,(476369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[95, 9, 3, 20, 132, 50],⟨areaIndex (2,4,7),false,(29337/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[96, 10, 4, 21, 96],⟨areaIndex (2,5,7),false,(141391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[97, 55, 20, 161, 26, 17],⟨areaIndex (1,2,8),true,(157957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,3, true⟩,[7, 154, 35, 162, 76, 40],⟨areaIndex (0,3,8),true,(3048/15625)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(3048/15625)⟩, ⟨areaIndex (1,2,8),true,(157957/1000000)⟩, ⟨areaIndex (2,5,7),false,(141391/500000)⟩,
   ⟨areaIndex (2,4,7),false,(29337/125000)⟩, ⟨areaIndex (3,5,7),false,(476369/1000000)⟩, ⟨areaIndex (3,4,7),false,(243229/500000)⟩,
   ⟨areaIndex (2,7,9),true,(72391/500000)⟩, ⟨areaIndex (2,5,7),true,(115013/1000000)⟩, ⟨areaIndex (2,3,7),false,(43323/100000)⟩,
   ⟨areaIndex (1,5,7),true,(59447/250000)⟩, ⟨areaIndex (0,3,7),false,(82831/200000)⟩, ⟨areaIndex (0,2,7),true,(1197/8000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,7), 8,0,7, true⟩,[8, 155, 36, 163, 11, 10],⟨areaIndex (0,7,8),false,(102113/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,2,4, false⟩,[9, 156, 37, 164, 137, 4],⟨areaIndex (2,4,8),false,(546617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,2,5, false⟩,[10, 157, 38, 165, 101, 4],⟨areaIndex (2,5,8),false,(578299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,3,4, false⟩,[11, 158, 39, 166, 79, 17],⟨areaIndex (3,4,8),true,(228593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[12, 159, 40, 167, 58, 160, 19],⟨areaIndex (4,5,8),true,(98499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,7, true⟩,[13, 160, 41, 168, 165, 10],⟨areaIndex (4,7,8),false,(128821/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,5,7, true⟩,[14, 161, 42, 169, 13, 10],⟨areaIndex (5,7,8),false,(247159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[4, 23, 43, 14, 202, 200, 36],⟨areaIndex (0,1,7),true,(139157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[141, 158, 161, 4, 49, 47, 185],⟨areaIndex (0,7,8),true,(113007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[142, 159, 162, 5, 22, 24, 41],⟨areaIndex (5,7,8),true,(145101/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[1, 165],⟨areaIndex (0,2,3),true,(712857/1000000)⟩⟩, .regular ⟨.polynomial 35,[166, 28],⟨areaIndex (2,3,4),true,(744709/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(744709/1000000)⟩, ⟨areaIndex (0,2,3),true,(712857/1000000)⟩, ⟨areaIndex (5,7,8),true,(145101/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(113007/1000000)⟩, ⟨areaIndex (0,1,7),true,(139157/1000000)⟩, ⟨areaIndex (5,7,8),false,(247159/1000000)⟩,
   ⟨areaIndex (4,7,8),false,(128821/500000)⟩, ⟨areaIndex (4,5,8),true,(98499/1000000)⟩, ⟨areaIndex (3,4,8),true,(228593/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(578299/1000000)⟩, ⟨areaIndex (2,4,8),false,(546617/1000000)⟩, ⟨areaIndex (0,7,8),false,(102113/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 36,[167, 2],⟨areaIndex (2,3,5),true,(744951/1000000)⟩⟩, .regular ⟨.polynomial 37,[5, 4, 180],⟨areaIndex (0,1,8),true,(86291/250000)⟩⟩,
   .regular ⟨.polynomial 38,[14, 45, 167],⟨areaIndex (0,3,9),true,(207823/500000)⟩⟩, .regular ⟨.polynomial 39,[16, 187, 178],⟨areaIndex (1,2,3),true,(343957/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[189, 25, 29],⟨areaIndex (1,3,5),true,(166223/250000)⟩⟩, .regular ⟨.polynomial 44,[177, 53, 34],⟨areaIndex (2,4,8),true,(341973/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[25, 24, 50],⟨areaIndex (2,5,9),true,(101279/250000)⟩⟩, .regular ⟨.polynomial 74,[15, 172, 169],⟨areaIndex (3,4,9),true,(414593/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[9, 180, 66, 44, 156],⟨areaIndex (0,2,7),true,(150669/1000000)⟩⟩, .regular ⟨.polynomial 50,[5, 75, 40, 9, 120],⟨areaIndex (1,2,4),true,(315783/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[11, 177, 63, 185, 30],⟨areaIndex (0,3,8),true,(12323/62500)⟩⟩, .regular ⟨.polynomial 52,[11, 178, 186, 37, 31],⟨areaIndex (3,4,8),true,(7299/31250)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(7299/31250)⟩, ⟨areaIndex (0,3,8),true,(12323/62500)⟩, ⟨areaIndex (1,2,4),true,(315783/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(150669/1000000)⟩, ⟨areaIndex (3,4,9),true,(414593/1000000)⟩, ⟨areaIndex (2,5,9),true,(101279/250000)⟩,
   ⟨areaIndex (2,4,8),true,(341973/1000000)⟩, ⟨areaIndex (1,3,5),true,(166223/250000)⟩, ⟨areaIndex (1,2,3),true,(343957/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(207823/500000)⟩, ⟨areaIndex (0,1,8),true,(86291/250000)⟩, ⟨areaIndex (2,3,5),true,(744951/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 76,[11, 179, 187, 37, 32],⟨areaIndex (3,5,8),true,(231637/1000000)⟩⟩, .regular ⟨.polynomial 53,[71, 181, 207, 13, 43],⟨areaIndex (0,3,4),true,(161609/500000)⟩⟩,
   .regular ⟨.polynomial 54,[4, 182, 196, 14, 165],⟨areaIndex (2,4,5),true,(60409/500000)⟩⟩, .regular ⟨.polynomial 77,[183, 60, 7, 42, 32],⟨areaIndex (4,5,9),true,(59067/500000)⟩⟩,
   .regular ⟨.polynomial 78,[221, 15, 78, 47, 166],⟨areaIndex (0,2,5),true,(77361/500000)⟩⟩, .regular ⟨.polynomial 57,[0, 185, 211, 16, 47],⟨areaIndex (0,3,5),true,(60093/200000)⟩⟩,
   .regular ⟨.polynomial 79,[42, 184, 207, 43, 40],⟨areaIndex (5,7,9),true,(157623/1000000)⟩⟩, .regular ⟨.polynomial 80,[55, 46, 191, 44, 36],⟨areaIndex (2,5,7),true,(122179/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[56, 1, 0, 186, 36],⟨areaIndex (2,7,9),true,(2618/15625)⟩⟩, .regular ⟨.polynomial 14,[22, 203, 21, 226, 7, 52, 171],⟨areaIndex (0,2,4),true,(25439/100000)⟩⟩,
   .regular ⟨.polynomial 82,[29, 196, 184, 21, 6, 197, 170],⟨areaIndex (5,8,9),true,(2571/25000)⟩⟩, .regular ⟨.polynomial 63,[202, 1, 26, 13, 21, 195, 33],⟨areaIndex (0,1,7),true,(167291/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(167291/1000000)⟩, ⟨areaIndex (5,8,9),true,(2571/25000)⟩, ⟨areaIndex (0,2,4),true,(25439/100000)⟩,
   ⟨areaIndex (2,7,9),true,(2618/15625)⟩, ⟨areaIndex (2,5,7),true,(122179/1000000)⟩, ⟨areaIndex (5,7,9),true,(157623/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(60093/200000)⟩, ⟨areaIndex (0,2,5),true,(77361/500000)⟩, ⟨areaIndex (4,5,9),true,(59067/500000)⟩,
   ⟨areaIndex (2,4,5),true,(60409/500000)⟩, ⟨areaIndex (0,3,4),true,(161609/500000)⟩, ⟨areaIndex (3,5,8),true,(231637/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 83,[191, 2, 27, 24, 13, 196, 34],⟨areaIndex (0,3,7),true,(230787/1000000)⟩⟩, .regular ⟨.polynomial 15,[191, 3, 214, 25, 22, 197, 47],⟨areaIndex (2,4,9),true,(215967/500000)⟩⟩,
   .regular ⟨.polynomial 64,[211, 19, 192, 57, 65, 6, 137],⟨areaIndex (1,7,9),true,(92293/500000)⟩⟩, .regular ⟨.polynomial 17,[28, 54, 9, 199, 10, 53, 138],⟨areaIndex (0,4,7),true,(166217/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[24, 55, 23, 200, 59, 54, 139],⟨areaIndex (1,4,7),true,(115467/500000)⟩⟩, .regular ⟨.polynomial 66,[30, 36, 11, 23, 12, 17, 140],⟨areaIndex (0,4,8),true,(46109/200000)⟩⟩,
   .regular ⟨.polynomial 84,[184, 36, 5, 192, 219, 18, 196],⟨areaIndex (0,4,8),false,(286071/500000)⟩⟩, .regular ⟨.polynomial 67,[67, 193, 198, 5, 206, 76, 176],⟨areaIndex (2,7,8),true,(121159/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[28, 34, 207, 53, 216, 12, 48],⟨areaIndex (1,2,8),true,(175043/1000000)⟩⟩, .regular ⟨.polynomial 86,[187, 38, 8, 10, 222, 20, 199],⟨areaIndex (0,5,8),false,(535069/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[216, 37, 228, 213, 239, 63, 39],⟨areaIndex (0,1,4),true,(13781/100000)⟩⟩, .regular ⟨.polynomial 19,[35, 38, 21, 3, 13, 202, 191],⟨areaIndex (4,7,8),true,(163423/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(163423/1000000)⟩, ⟨areaIndex (0,1,4),true,(13781/100000)⟩, ⟨areaIndex (0,5,8),false,(535069/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(175043/1000000)⟩, ⟨areaIndex (2,7,8),true,(121159/1000000)⟩, ⟨areaIndex (0,4,8),false,(286071/500000)⟩,
   ⟨areaIndex (0,4,8),true,(46109/200000)⟩, ⟨areaIndex (1,4,7),true,(115467/500000)⟩, ⟨areaIndex (0,4,7),true,(166217/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(92293/500000)⟩, ⟨areaIndex (2,4,9),true,(215967/500000)⟩, ⟨areaIndex (0,3,7),true,(230787/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 68,[35, 39, 18, 4, 19, 203, 192],⟨areaIndex (5,7,8),true,(150081/1000000)⟩⟩, .regular ⟨.polynomial 21,[36, 226, 19, 16, 20, 203, 193],⟨areaIndex (5,7,9),true,(181007/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[5, 222, 213],⟨areaIndex (1,2,3),true,(361043/1000000)⟩⟩, .regular ⟨.polynomial 71,[10, 218, 3],⟨areaIndex (1,4,8),true,(487357/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[76, 20, 65],⟨areaIndex (2,3,5),true,(746397/1000000)⟩⟩, .regular ⟨.polynomial 73,[216, 9, 208],⟨areaIndex (2,3,7),true,(307159/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[22, 10, 5],⟨areaIndex (2,5,8),true,(393419/1000000)⟩⟩, .regular ⟨.polynomial 29,[31, 208, 205],⟨areaIndex (3,4,9),true,(26223/62500)⟩⟩,
   .regular ⟨.polynomial 30,[31, 209, 21],⟨areaIndex (3,5,9),true,(427477/1000000)⟩⟩, .support 89 ⟨areaIndex (0,4,7), areaIndex (0,4,8), areaIndex (0,7,8), (1023/1000)⟩ [56, 14] ⟨areaIndex (0,4,7),false,(463391/1000000)⟩,
   .support 90 ⟨areaIndex (0,4,8), areaIndex (0,4,7), areaIndex (4,7,8), (1023/1000)⟩ [52, 0] ⟨areaIndex (0,4,8),false,(235493/500000)⟩, .support 91 ⟨areaIndex (0,5,7), areaIndex (0,5,8), areaIndex (0,7,8), (1023/1000)⟩ [58, 13] ⟨areaIndex (0,5,7),false,(214091/500000)⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(214091/500000)⟩, ⟨areaIndex (0,4,8),false,(235493/500000)⟩, ⟨areaIndex (0,4,7),false,(463391/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(427477/1000000)⟩, ⟨areaIndex (3,4,9),true,(26223/62500)⟩, ⟨areaIndex (2,5,8),true,(393419/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(307159/1000000)⟩, ⟨areaIndex (2,3,5),true,(746397/1000000)⟩, ⟨areaIndex (1,4,8),true,(487357/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(361043/1000000)⟩, ⟨areaIndex (5,7,9),true,(181007/1000000)⟩, ⟨areaIndex (5,7,8),true,(150081/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.support 92 ⟨areaIndex (0,5,8), areaIndex (0,5,7), areaIndex (5,7,8), (1023/1000)⟩ [53, 0] ⟨areaIndex (0,5,8),false,(212539/500000)⟩, .regular ⟨.polynomial 31,[10],⟨areaIndex (1,2,5),true,(361043/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[50],⟨areaIndex (2,4,5),false,(255291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[208, 24, 240, 27, 21, 11, 213],⟨areaIndex (4,7,8),true,(169039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[208, 10, 27, 43, 208],⟨areaIndex (0,2,7),false,(72283/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[208, 32, 242, 44, 39, 53, 9],⟨areaIndex (3,4,7),true,(200309/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[209, 33, 243, 45, 36, 13, 9],⟨areaIndex (3,5,7),true,(387797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[210, 34, 244, 46, 249, 40, 39],⟨areaIndex (4,5,7),true,(12773/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[204, 2, 228, 14, 212, 42],⟨areaIndex (0,3,7),false,(371323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[205, 3, 229, 15, 7, 52, 239],⟨areaIndex (1,5,7),true,(453/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[206, 4, 230, 16, 206],⟨areaIndex (2,3,7),false,(187977/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,4, false⟩,[207, 5, 231, 17, 207],⟨areaIndex (2,4,7),false,(32359/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(32359/200000)⟩, ⟨areaIndex (2,3,7),false,(187977/500000)⟩, ⟨areaIndex (1,5,7),true,(453/1600)⟩,
   ⟨areaIndex (0,3,7),false,(371323/1000000)⟩, ⟨areaIndex (4,5,7),true,(12773/125000)⟩, ⟨areaIndex (3,5,7),true,(387797/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(200309/500000)⟩, ⟨areaIndex (0,2,7),false,(72283/200000)⟩, ⟨areaIndex (4,7,8),true,(169039/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(255291/1000000)⟩, ⟨areaIndex (1,2,5),true,(361043/1000000)⟩, ⟨areaIndex (0,5,8),false,(212539/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[208, 6, 232, 18, 19, 45],⟨areaIndex (2,5,7),true,(122503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[209, 7, 233, 19, 209],⟨areaIndex (3,4,7),false,(469413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[210, 8, 234, 20, 173, 230],⟨areaIndex (3,5,7),false,(456767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[174, 8, 2, 21, 174],⟨areaIndex (2,5,7),false,(53011/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[175, 51, 21, 239, 25, 14],⟨areaIndex (1,2,8),true,(1549/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,2, true⟩,[6, 232, 33, 240, 221, 12],⟨areaIndex (0,2,8),false,(271907/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,2,4, false⟩,[7, 233, 34, 241, 214, 6],⟨areaIndex (2,4,8),false,(239691/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,2,5, false⟩,[8, 234, 35, 242, 178, 3],⟨areaIndex (2,5,8),false,(127681/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,2,7, false⟩,[9, 235, 36, 243, 9],⟨areaIndex (2,7,8),false,(94977/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,3,4, false⟩,[10, 236, 37, 244, 69, 15],⟨areaIndex (3,4,8),true,(7083/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[11, 237, 38, 245, 55, 238, 14],⟨areaIndex (4,5,8),true,(102153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,7, true⟩,[12, 238, 39, 246, 243, 9],⟨areaIndex (4,7,8),false,(21417/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(21417/100000)⟩, ⟨areaIndex (4,5,8),true,(102153/1000000)⟩, ⟨areaIndex (3,4,8),true,(7083/25000)⟩,
   ⟨areaIndex (2,7,8),false,(94977/500000)⟩, ⟨areaIndex (2,5,8),false,(127681/250000)⟩, ⟨areaIndex (2,4,8),false,(239691/500000)⟩,
   ⟨areaIndex (0,2,8),false,(271907/500000)⟩, ⟨areaIndex (1,2,8),true,(1549/8000)⟩, ⟨areaIndex (2,5,7),false,(53011/250000)⟩,
   ⟨areaIndex (3,5,7),false,(456767/1000000)⟩, ⟨areaIndex (3,4,7),false,(469413/1000000)⟩, ⟨areaIndex (2,5,7),true,(122503/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,7), 8,5,7, true⟩,[13, 239, 40, 247, 11, 9],⟨areaIndex (5,7,8),false,(100241/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[218, 235, 238, 3, 48, 45, 262],⟨areaIndex (0,7,8),true,(4851/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[219, 236, 239, 4, 19, 18, 36],⟨areaIndex (5,7,8),true,(43159/250000)⟩⟩, .regular ⟨.polynomial 34,[1, 242],⟨areaIndex (0,2,3),true,(5769/8000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 260, 251],⟨areaIndex (1,2,3),true,(3037/8000)⟩⟩, .regular ⟨.polynomial 93,[262, 48, 23],⟨areaIndex (1,3,4),true,(90569/125000)⟩⟩,
   .regular ⟨.polynomial 94,[49, 257, 26],⟨areaIndex (1,4,8),true,(492973/1000000)⟩⟩, .regular ⟨.polynomial 41,[21, 258, 4],⟨areaIndex (1,5,8),true,(548761/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[38, 252, 26],⟨areaIndex (2,3,4),true,(800777/1000000)⟩⟩, .regular ⟨.polynomial 96,[39, 20, 26],⟨areaIndex (2,3,5),true,(817459/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[21, 50, 7],⟨areaIndex (2,5,8),true,(208149/500000)⟩⟩, .regular ⟨.polynomial 3,[7, 255, 61, 41, 231],⟨areaIndex (0,2,7),true,(83491/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(83491/500000)⟩, ⟨areaIndex (2,5,8),true,(208149/500000)⟩, ⟨areaIndex (2,3,5),true,(817459/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(800777/1000000)⟩, ⟨areaIndex (1,5,8),true,(548761/1000000)⟩, ⟨areaIndex (1,4,8),true,(492973/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(90569/125000)⟩, ⟨areaIndex (1,2,3),true,(3037/8000)⟩, ⟨areaIndex (0,2,3),true,(5769/8000)⟩,
   ⟨areaIndex (5,7,8),true,(43159/250000)⟩, ⟨areaIndex (0,7,8),true,(4851/40000)⟩, ⟨areaIndex (5,7,8),false,(100241/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 50,[7, 69, 34, 3, 195],⟨areaIndex (1,2,4),true,(369327/1000000)⟩⟩, .regular ⟨.polynomial 4,[3, 257, 43, 70, 233],⟨areaIndex (2,5,7),true,(130103/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[10, 254, 68, 5, 197],⟨areaIndex (0,3,4),true,(339217/1000000)⟩⟩, .regular ⟨.polynomial 7,[238, 198, 10, 255, 6],⟨areaIndex (1,3,5),false,(968887/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[7, 255, 263, 34, 29],⟨areaIndex (3,4,8),true,(297189/1000000)⟩⟩, .regular ⟨.polynomial 76,[7, 256, 264, 34, 30],⟨areaIndex (3,5,8),true,(59629/200000)⟩⟩,
   .regular ⟨.polynomial 97,[55, 9, 3, 5, 241],⟨areaIndex (0,2,4),true,(10539/40000)⟩⟩, .regular ⟨.polynomial 98,[56, 20, 285, 12, 44],⟨areaIndex (1,4,5),true,(127231/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[1, 260, 286, 11, 41],⟨areaIndex (0,3,4),true,(24231/62500)⟩⟩, .regular ⟨.polynomial 54,[8, 261, 1, 12, 244],⟨areaIndex (2,4,5),true,(6093/40000)⟩⟩,
   .regular ⟨.polynomial 54,[245, 43, 9, 262, 13],⟨areaIndex (1,4,5),false,(242227/1000000)⟩⟩, .regular ⟨.polynomial 55,[300, 1, 289, 45, 0],⟨areaIndex (0,2,5),true,(197101/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(197101/1000000)⟩, ⟨areaIndex (1,4,5),false,(242227/1000000)⟩, ⟨areaIndex (2,4,5),true,(6093/40000)⟩,
   ⟨areaIndex (0,3,4),true,(24231/62500)⟩, ⟨areaIndex (1,4,5),true,(127231/1000000)⟩, ⟨areaIndex (0,2,4),true,(10539/40000)⟩,
   ⟨areaIndex (3,5,8),true,(59629/200000)⟩, ⟨areaIndex (3,4,8),true,(297189/1000000)⟩, ⟨areaIndex (1,3,5),false,(968887/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(339217/1000000)⟩, ⟨areaIndex (2,5,7),true,(130103/1000000)⟩, ⟨areaIndex (1,2,4),true,(369327/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 99,[301, 40, 290, 38, 1],⟨areaIndex (0,5,7),true,(73967/500000)⟩⟩, .regular ⟨.polynomial 56,[302, 26, 291, 17, 2],⟨areaIndex (0,5,8),true,(24991/100000)⟩⟩,
   .regular ⟨.polynomial 56,[303, 27, 292, 18, 49],⟨areaIndex (1,4,5),true,(142409/1000000)⟩⟩, .regular ⟨.polynomial 57,[3, 267, 293, 17, 48],⟨areaIndex (0,3,5),true,(184797/500000)⟩⟩,
   .regular ⟨.polynomial 100,[50, 268, 1, 18, 12],⟨areaIndex (2,4,5),true,(154807/1000000)⟩⟩, .regular ⟨.polynomial 101,[17, 268, 27, 59, 32],⟨areaIndex (0,3,7),true,(8683/31250)⟩⟩,
   .regular ⟨.polynomial 101,[18, 269, 28, 60, 45],⟨areaIndex (2,7,8),true,(7107/50000)⟩⟩, .regular ⟨.polynomial 102,[6, 0, 29, 17, 30],⟨areaIndex (0,2,7),true,(36717/200000)⟩⟩,
   .regular ⟨.polynomial 103,[2, 48, 7, 50, 41],⟨areaIndex (0,4,7),true,(47977/250000)⟩⟩, .regular ⟨.polynomial 104,[0, 272, 31, 51, 33],⟨areaIndex (0,3,7),true,(62037/200000)⟩⟩,
   .regular ⟨.polynomial 104,[1, 273, 32, 52, 49],⟨areaIndex (4,7,8),true,(178907/1000000)⟩⟩, .regular ⟨.polynomial 79,[10, 273, 296, 52, 50],⟨areaIndex (5,7,9),true,(104139/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(104139/500000)⟩, ⟨areaIndex (4,7,8),true,(178907/1000000)⟩, ⟨areaIndex (0,3,7),true,(62037/200000)⟩,
   ⟨areaIndex (0,4,7),true,(47977/250000)⟩, ⟨areaIndex (0,2,7),true,(36717/200000)⟩, ⟨areaIndex (2,7,8),true,(7107/50000)⟩,
   ⟨areaIndex (0,3,7),true,(8683/31250)⟩, ⟨areaIndex (2,4,5),true,(154807/1000000)⟩, ⟨areaIndex (0,3,5),true,(184797/500000)⟩,
   ⟨areaIndex (1,4,5),true,(142409/1000000)⟩, ⟨areaIndex (0,5,8),true,(24991/100000)⟩, ⟨areaIndex (0,5,7),true,(73967/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 105,[11, 1, 34, 52, 35],⟨areaIndex (0,4,7),true,(96913/500000)⟩⟩, .regular ⟨.polynomial 80,[67, 53, 281, 54, 47],⟨areaIndex (2,5,7),true,(71847/500000)⟩⟩,
   .regular ⟨.polynomial 106,[68, 35, 0, 277, 47],⟨areaIndex (2,7,8),true,(36337/250000)⟩⟩, .regular ⟨.polynomial 107,[283, 36, 0, 55, 39],⟨areaIndex (2,5,7),true,(18039/125000)⟩⟩,
   .regular ⟨.polynomial 108,[58, 4, 278, 56, 49],⟨areaIndex (4,7,9),true,(24509/100000)⟩⟩, .regular ⟨.polynomial 109,[59, 273, 280, 0, 41],⟨areaIndex (3,7,9),true,(70097/250000)⟩⟩,
   .regular ⟨.polynomial 110,[16, 3, 40, 31, 41],⟨areaIndex (0,2,8),true,(27063/62500)⟩⟩, .regular ⟨.polynomial 111,[17, 282, 41, 25, 42],⟨areaIndex (0,3,8),true,(296281/1000000)⟩⟩,
   .regular ⟨.polynomial 112,[18, 276, 42, 93, 43],⟨areaIndex (0,8,9),true,(89069/500000)⟩⟩, .regular ⟨.polynomial 113,[46, 277, 279, 42, 45],⟨areaIndex (5,8,9),true,(59661/500000)⟩⟩,
   .regular ⟨.polynomial 114,[278, 18, 0, 12, 10, 2, 45],⟨areaIndex (0,3,9),true,(82983/125000)⟩⟩, .regular ⟨.polynomial 115,[44, 26, 286, 313, 29, 10, 56],⟨areaIndex (0,4,8),true,(291981/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(291981/1000000)⟩, ⟨areaIndex (0,3,9),true,(82983/125000)⟩, ⟨areaIndex (5,8,9),true,(59661/500000)⟩,
   ⟨areaIndex (0,8,9),true,(89069/500000)⟩, ⟨areaIndex (0,3,8),true,(296281/1000000)⟩, ⟨areaIndex (0,2,8),true,(27063/62500)⟩,
   ⟨areaIndex (3,7,9),true,(70097/250000)⟩, ⟨areaIndex (4,7,9),true,(24509/100000)⟩, ⟨areaIndex (2,5,7),true,(18039/125000)⟩,
   ⟨areaIndex (2,7,8),true,(36337/250000)⟩, ⟨areaIndex (2,5,7),true,(71847/500000)⟩, ⟨areaIndex (0,4,7),true,(96913/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 116,[280, 314, 2, 11, 12, 0, 47],⟨areaIndex (0,4,9),true,(115459/250000)⟩⟩, .regular ⟨.polynomial 117,[67, 25, 293, 21, 79, 315, 269],⟨areaIndex (0,5,7),true,(10199/62500)⟩⟩,
   .regular ⟨.polynomial 59,[41, 0, 290, 18, 21, 16, 233],⟨areaIndex (0,4,7),true,(215839/1000000)⟩⟩, .regular ⟨.polynomial 11,[42, 25, 291, 8, 22, 7, 234],⟨areaIndex (0,4,8),true,(31561/100000)⟩⟩,
   .regular ⟨.polynomial 118,[43, 50, 296, 8, 82, 0, 58],⟨areaIndex (3,4,7),true,(50939/125000)⟩⟩, .regular ⟨.polynomial 119,[43, 51, 13, 9, 83, 27, 62],⟨areaIndex (0,2,8),true,(29919/62500)⟩⟩,
   .regular ⟨.polynomial 13,[45, 315, 298, 7, 84, 5, 64],⟨areaIndex (0,2,9),true,(4739/8000)⟩⟩, .regular ⟨.polynomial 120,[2, 10, 294, 6, 38, 316, 55],⟨areaIndex (0,3,9),true,(334273/500000)⟩⟩,
   .regular ⟨.polynomial 121,[302, 93, 0, 43, 1, 50, 277],⟨areaIndex (0,2,3),true,(385163/500000)⟩⟩, .regular ⟨.polynomial 14,[0, 30, 48, 334, 36, 79, 41],⟨areaIndex (0,2,4),true,(334557/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[7, 304, 319, 49, 9, 88, 286],⟨areaIndex (4,7,9),true,(52571/200000)⟩⟩, .regular ⟨.polynomial 83,[298, 1, 57, 50, 15, 303, 64],⟨areaIndex (0,3,7),true,(81241/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(81241/250000)⟩, ⟨areaIndex (4,7,9),true,(52571/200000)⟩, ⟨areaIndex (0,2,4),true,(334557/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(385163/500000)⟩, ⟨areaIndex (0,3,9),true,(334273/500000)⟩, ⟨areaIndex (0,2,9),true,(4739/8000)⟩,
   ⟨areaIndex (0,2,8),true,(29919/62500)⟩, ⟨areaIndex (3,4,7),true,(50939/125000)⟩, ⟨areaIndex (0,4,8),true,(31561/100000)⟩,
   ⟨areaIndex (0,4,7),true,(215839/1000000)⟩, ⟨areaIndex (0,5,7),true,(10199/62500)⟩, ⟨areaIndex (0,4,9),true,(115459/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 83,[299, 2, 58, 51, 16, 304, 75],⟨areaIndex (2,4,8),true,(104883/250000)⟩⟩, .regular ⟨.polynomial 15,[19, 3, 322, 52, 5, 305, 76],⟨areaIndex (2,4,9),true,(310313/500000)⟩⟩,
   .regular ⟨.polynomial 122,[302, 8, 328, 309, 34, 1, 66],⟨areaIndex (0,3,4),true,(81541/200000)⟩⟩, .regular ⟨.polynomial 123,[34, 3, 329, 93, 39, 10, 72],⟨areaIndex (0,2,4),true,(174261/500000)⟩⟩,
   .regular ⟨.polynomial 67,[94, 298, 303, 2, 311, 5, 281],⟨areaIndex (2,7,8),true,(2493/15625)⟩⟩, .regular ⟨.polynomial 19,[56, 63, 2, 0, 1, 304, 65],⟨areaIndex (0,2,3),true,(227129/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(227129/250000)⟩, ⟨areaIndex (2,7,8),true,(2493/15625)⟩, ⟨areaIndex (0,2,4),true,(174261/500000)⟩,
   ⟨areaIndex (0,3,4),true,(81541/200000)⟩, ⟨areaIndex (2,4,9),true,(310313/500000)⟩, ⟨areaIndex (2,4,8),true,(104883/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 294)
    (index := areaIndex (0,2,3)) (low := (227129/250000))
    (high := (179872185911/200000000000)) hb24
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmmpmmStage0
