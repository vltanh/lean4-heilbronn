module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhhhhStage1
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.RegionFacts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ArcCapacity
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.Extrema
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.InitialSigns
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.JointRegions

/-! The sign deductions for BC_EF/rmpmmpmmpLHHHHH-1 in the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhhhhStage1.Signs

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint signed_areaVars_index)
open OneCorner.Pentagon (triangleCost)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "V" => hull a h b c e f X
local notation "U" => (1 : Fin 7)
local notation "V'" => (4 : Fin 7)

def holds0 : List SFact := baseSigns ++ signsBCEF ++ [Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true]

theorem add_fact {P : ℕ → Point} {tb : List SFact} {fact : SFact}
    (hf : SFact.Holds P fact) (ht : AllHold (SFact.Holds P) tb) :
    AllHold (SFact.Holds P) (fact::tb) := by
  intro f h
  rcases List.mem_cons.mp h with rfl | h
  · exact hf
  · exact ht f h


def holds1 : List SFact := (Bracket.fact (1,3,6) true) :: holds0

theorem infer1 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds0) :
    SFact.Holds W (Bracket.fact (1,3,6) true) := by
  exact S.joint_deduction hc hs (Bracket.fact (1,3,6) true) (by decide +kernel)

def holds2 : List SFact := (Bracket.fact (1,6,9) false) :: holds1

theorem infer2 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds1) :
    SFact.Holds W (Bracket.fact (1,6,9) false) := by
  exact S.joint_deduction hc hs (Bracket.fact (1,6,9) false) (by decide +kernel)

def holds3 : List SFact := (Bracket.fact (3,5,7) true) :: holds2

theorem infer3 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds2) :
    SFact.Holds W (Bracket.fact (3,5,7) true) := by
  exact S.joint_deduction hc hs (Bracket.fact (3,5,7) true) (by decide +kernel)

def holds4 : List SFact := (Bracket.fact (1,3,8) true) :: holds3

theorem infer4 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds3) :
    SFact.Holds W (Bracket.fact (1,3,8) true) := by
  exact S.joint_deduction hc hs (Bracket.fact (1,3,8) true) (by decide +kernel)

def holds5 : List SFact := (Bracket.fact (1,8,9) false) :: holds4

theorem infer5 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds4) :
    SFact.Holds W (Bracket.fact (1,8,9) false) := by
  exact S.joint_deduction hc hs (Bracket.fact (1,8,9) false) (by decide +kernel)

def holds6 : List SFact := (Bracket.fact (0,2,6) true) :: holds5

theorem infer6 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds5) :
    SFact.Holds W (Bracket.fact (0,2,6) true) := by
  apply box_sign S hbox (0,2,6) true [((-1),[2, 7]), ((1),[0, 2]), ((-1),[0, 6])] (2372890187/50000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds7 : List SFact := (Bracket.fact (0,2,7) true) :: holds6

theorem infer7 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds6) :
    SFact.Holds W (Bracket.fact (0,2,7) true) := by
  apply box_sign S hbox (0,2,7) true [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (-1209862357/5000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds8 : List SFact := (Bracket.fact (0,2,8) true) :: holds7

theorem infer8 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds7) :
    SFact.Holds W (Bracket.fact (0,2,8) true) := by
  apply box_sign S hbox (0,2,8) true [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (-1912951787113/4000000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds9 : List SFact := (Bracket.fact (0,4,6) false) :: holds8

theorem infer9 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds8) :
    SFact.Holds W (Bracket.fact (0,4,6) false) := by
  apply box_sign S hbox (0,4,6) false [((1),[4, 7]), ((-1),[0, 4]), ((-1),[6]), ((1),[0, 6])] (-279073512799/4000000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds10 : List SFact := (Bracket.fact (0,8,9) false) :: holds9

theorem infer10 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds9) :
    SFact.Holds W (Bracket.fact (0,8,9) false) := by
  apply box_sign S hbox (0,8,9) false [((1),[10, 13]), ((-1),[0, 10]), ((-1),[11, 12]), ((1),[0, 12])] (-368697058319/2000000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds11 : List SFact := (Bracket.fact (1,4,6) false) :: holds10

theorem infer11 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds10) :
    SFact.Holds W (Bracket.fact (1,4,6) false) := by
  apply box_sign S hbox (1,4,6) false [((1),[4, 7]), ((-1),[1, 7]), ((-1),[6]), ((1),[1])] (48153/1000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds12 : List SFact := (Bracket.fact (1,5,6) false) :: holds11

theorem infer12 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds11) :
    SFact.Holds W (Bracket.fact (1,5,6) false) := by
  apply box_sign S hbox (1,5,6) false [((-1),[1, 7]), ((-1),[5, 6]), ((1),[1, 5])] (-349575383/50000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds13 : List SFact := (Bracket.fact (1,6,7) false) :: holds12

theorem infer13 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds12) :
    SFact.Holds W (Bracket.fact (1,6,7) false) := by
  apply box_sign S hbox (1,6,7) false [((1),[6, 9]), ((-1),[1, 9]), ((-1),[7, 8]), ((1),[1, 7])] (92310844039/1000000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds14 : List SFact := (Bracket.fact (1,7,9) false) :: holds13

theorem infer14 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds13) :
    SFact.Holds W (Bracket.fact (1,7,9) false) := by
  apply box_sign S hbox (1,7,9) false [((1),[8, 13]), ((-1),[1, 13]), ((-1),[9, 12]), ((1),[1, 9])] (-388671093/500000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds15 : List SFact := (Bracket.fact (2,4,8) false) :: holds14

theorem infer15 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds14) :
    SFact.Holds W (Bracket.fact (2,4,8) false) := by
  apply box_sign S hbox (2,4,8) false [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (-63737810957/250000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds16 : List SFact := (Bracket.fact (2,6,7) false) :: holds15

theorem infer16 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds15) :
    SFact.Holds W (Bracket.fact (2,6,7) false) := by
  apply box_sign S hbox (2,6,7) false [((1),[6, 9]), ((-1),[2, 9]), ((-1),[7, 8]), ((1),[2, 7])] (4812782031/1000000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds17 : List SFact := (Bracket.fact (2,6,8) false) :: holds16

theorem infer17 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds16) :
    SFact.Holds W (Bracket.fact (2,6,8) false) := by
  apply box_sign S hbox (2,6,8) false [((1),[6, 11]), ((-1),[2, 11]), ((-1),[7, 10]), ((1),[2, 7])] (-127172166307/1000000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds18 : List SFact := (Bracket.fact (3,5,6) true) :: holds17

theorem infer18 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds17) :
    SFact.Holds W (Bracket.fact (3,5,6) true) := by
  apply box_sign S hbox (3,5,6) true [((1),[7]), ((1),[5, 6]), ((-1),[5]), ((-1),[3, 6])] (-92331779597/500000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds19 : List SFact := (Bracket.fact (4,6,7) true) :: holds18

theorem infer19 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds18) :
    SFact.Holds W (Bracket.fact (4,6,7) true) := by
  apply box_sign S hbox (4,6,7) true [((-1),[6, 9]), ((1),[6]), ((1),[4, 9]), ((1),[7, 8]), ((-1),[4, 7]), ((-1),[8])] (34418466497/1000000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds20 : List SFact := (Bracket.fact (4,6,8) true) :: holds19

theorem infer20 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds19) :
    SFact.Holds W (Bracket.fact (4,6,8) true) := by
  apply box_sign S hbox (4,6,8) true [((-1),[6, 11]), ((1),[6]), ((1),[4, 11]), ((1),[7, 10]), ((-1),[4, 7]), ((-1),[10])] (-6235887179/62500000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds21 : List SFact := (Bracket.fact (4,6,9) true) :: holds20

theorem infer21 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds20) :
    SFact.Holds W (Bracket.fact (4,6,9) true) := by
  apply box_sign S hbox (4,6,9) true [((-1),[6, 13]), ((1),[6]), ((1),[4, 13]), ((1),[7, 12]), ((-1),[4, 7]), ((-1),[12])] (-24582306241/400000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds22 : List SFact := (Bracket.fact (4,7,9) true) :: holds21

theorem infer22 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds21) :
    SFact.Holds W (Bracket.fact (4,7,9) true) := by
  apply box_sign S hbox (4,7,9) true [((-1),[8, 13]), ((1),[8]), ((1),[4, 13]), ((1),[9, 12]), ((-1),[4, 9]), ((-1),[12])] (5232044179/500000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds23 : List SFact := (Bracket.fact (5,6,7) true) :: holds22

theorem infer23 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds22) :
    SFact.Holds W (Bracket.fact (5,6,7) true) := by
  apply box_sign S hbox (5,6,7) true [((-1),[6, 9]), ((1),[5, 6]), ((1),[7, 8]), ((-1),[5, 8])] (78797528529/1000000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds24 : List SFact := (Bracket.fact (5,6,8) true) :: holds23

theorem infer24 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds23) :
    SFact.Holds W (Bracket.fact (5,6,8) true) := by
  apply box_sign S hbox (5,6,8) true [((-1),[6, 11]), ((1),[5, 6]), ((1),[7, 10]), ((-1),[5, 10])] (-23847078479/250000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds25 : List SFact := (Bracket.fact (5,6,9) true) :: holds24

theorem infer25 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds24) :
    SFact.Holds W (Bracket.fact (5,6,9) true) := by
  apply box_sign S hbox (5,6,9) true [((-1),[6, 13]), ((1),[5, 6]), ((1),[7, 12]), ((-1),[5, 12])] (73400293451/2000000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds26 : List SFact := (Bracket.fact (5,8,9) false) :: holds25

theorem infer26 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds25) :
    SFact.Holds W (Bracket.fact (5,8,9) false) := by
  apply box_sign S hbox (5,8,9) false [((1),[10, 13]), ((-1),[5, 10]), ((-1),[11, 12]), ((1),[5, 12])] (-5022361251/100000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds27 : List SFact := (Bracket.fact (6,7,8) true) :: holds26

theorem infer27 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds26) :
    SFact.Holds W (Bracket.fact (6,7,8) true) := by
  apply box_sign S hbox (6,7,8) true [((-1),[8, 11]), ((1),[7, 8]), ((1),[6, 11]), ((1),[9, 10]), ((-1),[6, 9]), ((-1),[7, 10])] (22563818041/500000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds28 : List SFact := (Bracket.fact (6,8,9) false) :: holds27

theorem infer28 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds27) :
    SFact.Holds W (Bracket.fact (6,8,9) false) := by
  apply box_sign S hbox (6,8,9) false [((1),[10, 13]), ((-1),[7, 10]), ((-1),[6, 13]), ((-1),[11, 12]), ((1),[6, 11]), ((1),[7, 12])] (-3612085511/62500000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds29 : List SFact := (Bracket.fact (6,7,3) true) :: holds28

theorem infer29 (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) holds28) :
    SFact.Holds W (Bracket.fact (6,7,3) true) := by
  have hOut : ¬ InTriangle (W 3) (W 1) (W 7) (W 6) :=
    S.vertex_not_in_triangle 4 1 7 6 (by decide) (by decide) (by decide)
  have hne := S.domain.nonzero (a := 7) (b := 6) (c := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (7,6,3) false
  change sarea (W 7) (W 6) (W 3) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨(Bracket.read_sound hs (b := (1,7,3)) (sg := true) (by decide +kernel)), hp, (Bracket.read_sound hs (b := (6,1,3)) (sg := true) (by decide +kernel))⟩

def holds30 : List SFact := (Bracket.fact (6,4,2) false) :: holds29

theorem infer30 (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) holds29) :
    SFact.Holds W (Bracket.fact (6,4,2) false) := by
  have hOut : ¬ InTriangle (W 2) (W 4) (W 5) (W 6) :=
    S.vertex_not_in_triangle 2 4 5 6 (by decide) (by decide) (by decide)
  have hne := S.domain.nonzero (a := 6) (b := 4) (c := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (6,4,2) false
  change sarea (W 6) (W 4) (W 2) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨(Bracket.read_sound hs (b := (4,5,2)) (sg := true) (by decide +kernel)), (Bracket.read_sound hs (b := (5,6,2)) (sg := true) (by decide +kernel)), hp⟩

def holds31 : List SFact := (Bracket.fact (8,0,6) false) :: holds30

theorem infer31 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds30) :
    SFact.Holds W (Bracket.fact (8,0,6) false) := by
  have hOut : ¬ InTriangle (W 6) (W 0) (W 2) (W 8) :=
    by
      intro hi
      have hp : ∀ j ∈ ([7, 6] : List ℕ), InsideTriangle (W j) (W 0) (W 2) (W 8) := by
        simp only [List.forall_mem_cons]
        exact ⟨Or.inl ⟨(Bracket.read_sound hs (b := (0,2,7)) (sg := true) (by decide +kernel)), (Bracket.read_sound hs (b := (2,8,7)) (sg := true) (by decide +kernel)), (Bracket.read_sound hs (b := (8,0,7)) (sg := true) (by decide +kernel))⟩, Or.inl hi, List.forall_mem_nil _⟩
      have hc := S.domain.triangle_cost (a := 0) (b := 2) (c := 8)
        (by decide) (by simp) (by decide) hp
      rw [abs_of_pos (inTri_pos hi)] at hc
      have hu := box_seed hbox hs (0,2,8) true false
          [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (2774643475473/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at hu
      rw [← signed_areaVars_index (0,2,8) true hs
        (by decide) (by decide +kernel)] at hu
      norm_num [triangleCost,OneCorner.Pentagon.σ,sgArea,Bracket.eval,pointAt,cloud,sarea] at hc hu
      linarith only [hc,hu]
  have hne := S.domain.nonzero (a := 8) (b := 0) (c := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (8,0,6) false
  change sarea (W 8) (W 0) (W 6) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨(Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel)), (Bracket.read_sound hs (b := (2,8,6)) (sg := true) (by decide +kernel)), hp⟩

def holds32 : List SFact := (Bracket.fact (8,1,6) false) :: holds31

theorem infer32 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds31) :
    SFact.Holds W (Bracket.fact (8,1,6) false) := by
  have hOut : ¬ InTriangle (W 6) (W 1) (W 2) (W 8) :=
    by
      intro hi
      have hp : ∀ j ∈ ([7, 6] : List ℕ), InsideTriangle (W j) (W 1) (W 2) (W 8) := by
        simp only [List.forall_mem_cons]
        exact ⟨Or.inl ⟨(Bracket.read_sound hs (b := (1,2,7)) (sg := true) (by decide +kernel)), (Bracket.read_sound hs (b := (2,8,7)) (sg := true) (by decide +kernel)), (Bracket.read_sound hs (b := (8,1,7)) (sg := true) (by decide +kernel))⟩, Or.inl hi, List.forall_mem_nil _⟩
      have hc := S.domain.triangle_cost (a := 1) (b := 2) (c := 8)
        (by decide) (by simp) (by decide) hp
      rw [abs_of_pos (inTri_pos hi)] at hc
      have hu := box_seed hbox hs (1,2,8) true false
          [((1),[2, 11]), ((-1),[1, 11])] (9228349713/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at hu
      rw [← signed_areaVars_index (1,2,8) true hs
        (by decide) (by decide +kernel)] at hu
      norm_num [triangleCost,OneCorner.Pentagon.σ,sgArea,Bracket.eval,pointAt,cloud,sarea] at hc hu
      linarith only [hc,hu]
  have hne := S.domain.nonzero (a := 8) (b := 1) (c := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (8,1,6) false
  change sarea (W 8) (W 1) (W 6) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨(Bracket.read_sound hs (b := (1,2,6)) (sg := true) (by decide +kernel)), (Bracket.read_sound hs (b := (2,8,6)) (sg := true) (by decide +kernel)), hp⟩

def holds33 : List SFact := (Bracket.fact (3,6,8) false) :: holds32

theorem infer33 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds32) :
    SFact.Holds W (Bracket.fact (3,6,8) false) := by
  have hOut : ¬ InTriangle (W 8) (W 2) (W 3) (W 6) :=
    by
      intro hi
      have hp : ∀ j ∈ ([7, 8] : List ℕ), InsideTriangle (W j) (W 2) (W 3) (W 6) := by
        simp only [List.forall_mem_cons]
        exact ⟨Or.inl ⟨(Bracket.read_sound hs (b := (2,3,7)) (sg := true) (by decide +kernel)), (Bracket.read_sound hs (b := (3,6,7)) (sg := true) (by decide +kernel)), (Bracket.read_sound hs (b := (6,2,7)) (sg := true) (by decide +kernel))⟩, Or.inl hi, List.forall_mem_nil _⟩
      have hc := S.domain.triangle_cost (a := 2) (b := 3) (c := 6)
        (by decide) (by simp) (by decide) hp
      rw [abs_of_pos (inTri_pos hi)] at hc
      have hu := box_seed hbox hs (2,3,6) true false
          [((1),[7]), ((-1),[2, 7]), ((-1),[3, 6]), ((1),[2, 3])] (10273307807/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at hu
      rw [← signed_areaVars_index (2,3,6) true hs
        (by decide) (by decide +kernel)] at hu
      norm_num [triangleCost,OneCorner.Pentagon.σ,sgArea,Bracket.eval,pointAt,cloud,sarea] at hc hu
      linarith only [hc,hu]
  have hne := S.domain.nonzero (a := 3) (b := 6) (c := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (3,6,8) false
  change sarea (W 3) (W 6) (W 8) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨(Bracket.read_sound hs (b := (2,3,8)) (sg := true) (by decide +kernel)), hp, (Bracket.read_sound hs (b := (6,2,8)) (sg := true) (by decide +kernel))⟩

def holds34 : List SFact := (Bracket.fact (6,7,0) false) :: holds33

theorem infer34 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds33) :
    SFact.Holds W (Bracket.fact (6,7,0) false) := by
  have hOut : ¬ InTriangle (W 0) (W 6) (W 7) (W 8) :=
    by
      intro hi
      have hp : ∀ j ∈ ([0] : List ℕ), InsideTriangle (W j) (W 6) (W 7) (W 8) := by
        simp only [List.forall_mem_cons]
        exact ⟨Or.inl hi, List.forall_mem_nil _⟩
      have hc := S.domain.triangle_cost (a := 6) (b := 7) (c := 8)
        (by decide) (by simp) (by decide) hp
      rw [abs_of_pos (inTri_pos hi)] at hc
      have hu := box_seed hbox hs (6,7,8) true false
          [((1),[8, 11]), ((-1),[7, 8]), ((-1),[6, 11]), ((-1),[9, 10]), ((1),[6, 9]), ((1),[7, 10])] (241390829583/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at hu
      rw [← signed_areaVars_index (6,7,8) true hs
        (by decide) (by decide +kernel)] at hu
      norm_num [triangleCost,OneCorner.Pentagon.σ,sgArea,Bracket.eval,pointAt,cloud,sarea] at hc hu
      linarith only [hc,hu]
  have hne := S.domain.nonzero (a := 6) (b := 7) (c := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (6,7,0) false
  change sarea (W 6) (W 7) (W 0) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨hp, (Bracket.read_sound hs (b := (7,8,0)) (sg := true) (by decide +kernel)), (Bracket.read_sound hs (b := (8,6,0)) (sg := true) (by decide +kernel))⟩

def holds35 : List SFact := (Bracket.fact (0,3,6) true) :: holds34

theorem infer35  (hs : AllHold (SFact.Holds W) holds34) :
    SFact.Holds W (Bracket.fact (0,3,6) true) := by
  exact Plucker.infer_sound hs (p := ⟨0,1,3,6,8⟩) (by decide +kernel)

def holds36 : List SFact := (Bracket.fact (0,6,9) false) :: holds35

theorem infer36  (hs : AllHold (SFact.Holds W) holds35) :
    SFact.Holds W (Bracket.fact (0,6,9) false) := by
  exact Plucker.infer_sound hs (p := ⟨0,1,3,6,9⟩) (by decide +kernel)

theorem signs_hold (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V')
    (hbox : box.Holds (physical a h b c e f X)) (ht0 : AllHold (SFact.Holds W) holds0) :
    AllHold (SFact.Holds W) facts := by
  have ht1 := add_fact (infer1 S hc ht0) ht0
  have ht2 := add_fact (infer2 S hc ht1) ht1
  have ht3 := add_fact (infer3 S hc ht2) ht2
  have ht4 := add_fact (infer4 S hc ht3) ht3
  have ht5 := add_fact (infer5 S hc ht4) ht4
  have ht6 := add_fact (infer6 S hbox ht5) ht5
  have ht7 := add_fact (infer7 S hbox ht6) ht6
  have ht8 := add_fact (infer8 S hbox ht7) ht7
  have ht9 := add_fact (infer9 S hbox ht8) ht8
  have ht10 := add_fact (infer10 S hbox ht9) ht9
  have ht11 := add_fact (infer11 S hbox ht10) ht10
  have ht12 := add_fact (infer12 S hbox ht11) ht11
  have ht13 := add_fact (infer13 S hbox ht12) ht12
  have ht14 := add_fact (infer14 S hbox ht13) ht13
  have ht15 := add_fact (infer15 S hbox ht14) ht14
  have ht16 := add_fact (infer16 S hbox ht15) ht15
  have ht17 := add_fact (infer17 S hbox ht16) ht16
  have ht18 := add_fact (infer18 S hbox ht17) ht17
  have ht19 := add_fact (infer19 S hbox ht18) ht18
  have ht20 := add_fact (infer20 S hbox ht19) ht19
  have ht21 := add_fact (infer21 S hbox ht20) ht20
  have ht22 := add_fact (infer22 S hbox ht21) ht21
  have ht23 := add_fact (infer23 S hbox ht22) ht22
  have ht24 := add_fact (infer24 S hbox ht23) ht23
  have ht25 := add_fact (infer25 S hbox ht24) ht24
  have ht26 := add_fact (infer26 S hbox ht25) ht25
  have ht27 := add_fact (infer27 S hbox ht26) ht26
  have ht28 := add_fact (infer28 S hbox ht27) ht27
  have ht29 := add_fact (infer29 S ht28) ht28
  have ht30 := add_fact (infer30 S ht29) ht29
  have ht31 := add_fact (infer31 S hbox ht30) ht30
  have ht32 := add_fact (infer32 S hbox ht31) ht31
  have ht33 := add_fact (infer33 S hbox ht32) ht32
  have ht34 := add_fact (infer34 S hbox ht33) ht33
  have ht35 := add_fact (infer35 ht34) ht34
  have ht36 := add_fact (infer36 ht35) ht35
  have hall : facts.all (holds36.contains) = true := by decide +kernel
  intro f hf
  exact ht36 f (List.contains_iff_mem.mp (List.all_eq_true.mp hall f hf))

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhhhhStage1.Signs
