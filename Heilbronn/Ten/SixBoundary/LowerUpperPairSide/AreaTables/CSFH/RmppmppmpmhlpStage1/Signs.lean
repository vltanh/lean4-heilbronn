module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhlpStage1
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.RegionFacts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ArcCapacity
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.Extrema
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.InitialSigns
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.JointRegions

/-! The sign deductions for CS_FH/rmppmppmpmHLp-1 in the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhlpStage1.Signs

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint signed_areaVars_index)
open OneCorner.Pentagon (triangleCost)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "V" => hull a h b c e f X
local notation "U" => (2 : Fin 7)
local notation "V'" => (5 : Fin 7)

def holds0 : List SFact := baseSigns ++ signsCSFH ++ [Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (0,2,6) true]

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

def holds3 : List SFact := (Bracket.fact (0,4,7) false) :: holds2

theorem infer3 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds2) :
    SFact.Holds W (Bracket.fact (0,4,7) false) := by
  exact S.joint_deduction hc hs (Bracket.fact (0,4,7) false) (by decide +kernel)

def holds4 : List SFact := (Bracket.fact (1,4,7) false) :: holds3

theorem infer4 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds3) :
    SFact.Holds W (Bracket.fact (1,4,7) false) := by
  exact S.joint_deduction hc hs (Bracket.fact (1,4,7) false) (by decide +kernel)

def holds5 : List SFact := (Bracket.fact (3,5,7) true) :: holds4

theorem infer5 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds4) :
    SFact.Holds W (Bracket.fact (3,5,7) true) := by
  exact S.joint_deduction hc hs (Bracket.fact (3,5,7) true) (by decide +kernel)

def holds6 : List SFact := (Bracket.fact (1,3,8) true) :: holds5

theorem infer6 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds5) :
    SFact.Holds W (Bracket.fact (1,3,8) true) := by
  exact S.joint_deduction hc hs (Bracket.fact (1,3,8) true) (by decide +kernel)

def holds7 : List SFact := (Bracket.fact (0,8,9) false) :: holds6

theorem infer7 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds6) :
    SFact.Holds W (Bracket.fact (0,8,9) false) := by
  exact S.joint_deduction hc hs (Bracket.fact (0,8,9) false) (by decide +kernel)

def holds8 : List SFact := (Bracket.fact (1,8,9) false) :: holds7

theorem infer8 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds7) :
    SFact.Holds W (Bracket.fact (1,8,9) false) := by
  exact S.joint_deduction hc hs (Bracket.fact (1,8,9) false) (by decide +kernel)

def holds9 : List SFact := (Bracket.fact (1,4,8) true) :: holds8

theorem infer9 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds8) :
    SFact.Holds W (Bracket.fact (1,4,8) true) := by
  exact S.joint_deduction hc hs (Bracket.fact (1,4,8) true) (by decide +kernel)

def holds10 : List SFact := (Bracket.fact (2,4,8) true) :: holds9

theorem infer10 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds9) :
    SFact.Holds W (Bracket.fact (2,4,8) true) := by
  exact S.joint_deduction hc hs (Bracket.fact (2,4,8) true) (by decide +kernel)

def holds11 : List SFact := (Bracket.fact (6,7,8) true) :: holds10

theorem infer11 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds10) :
    SFact.Holds W (Bracket.fact (6,7,8) true) := by
  exact S.joint_deduction hc hs (Bracket.fact (6,7,8) true) (by decide +kernel)

def holds12 : List SFact := (Bracket.fact (0,3,6) false) :: holds11

theorem infer12 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds11) :
    SFact.Holds W (Bracket.fact (0,3,6) false) := by
  apply box_sign S hbox (0,3,6) false [((1),[7]), ((-1),[0]), ((-1),[3, 6]), ((1),[0, 6])] (1004010813/50000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds13 : List SFact := (Bracket.fact (0,4,6) false) :: holds12

theorem infer13 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds12) :
    SFact.Holds W (Bracket.fact (0,4,6) false) := by
  apply box_sign S hbox (0,4,6) false [((1),[4, 7]), ((-1),[0, 4]), ((-1),[6]), ((1),[0, 6])] (-52599026401/1000000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds14 : List SFact := (Bracket.fact (0,6,7) true) :: holds13

theorem infer14 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds13) :
    SFact.Holds W (Bracket.fact (0,6,7) true) := by
  apply box_sign S hbox (0,6,7) true [((-1),[6, 9]), ((1),[0, 6]), ((1),[7, 8]), ((-1),[0, 8])] (4152595967/62500000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds15 : List SFact := (Bracket.fact (0,6,8) true) :: holds14

theorem infer15 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds14) :
    SFact.Holds W (Bracket.fact (0,6,8) true) := by
  apply box_sign S hbox (0,6,8) true [((-1),[6, 11]), ((1),[0, 6]), ((1),[7, 10]), ((-1),[0, 10])] (-19054235757/500000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds16 : List SFact := (Bracket.fact (1,7,9) false) :: holds15

theorem infer16 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds15) :
    SFact.Holds W (Bracket.fact (1,7,9) false) := by
  apply box_sign S hbox (1,7,9) false [((1),[8, 13]), ((-1),[1, 13]), ((-1),[9, 12]), ((1),[1, 9])] (28830942201/1000000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds17 : List SFact := (Bracket.fact (2,4,6) true) :: holds16

theorem infer17 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds16) :
    SFact.Holds W (Bracket.fact (2,4,6) true) := by
  apply box_sign S hbox (2,4,6) true [((-1),[4, 7]), ((1),[2, 7]), ((1),[6]), ((-1),[2])] (-82969/1000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds18 : List SFact := (Bracket.fact (2,6,7) false) :: holds17

theorem infer18 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds17) :
    SFact.Holds W (Bracket.fact (2,6,7) false) := by
  apply box_sign S hbox (2,6,7) false [((1),[6, 9]), ((-1),[2, 9]), ((-1),[7, 8]), ((1),[2, 7])] (-2300571949/500000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds19 : List SFact := (Bracket.fact (3,5,6) true) :: holds18

theorem infer19 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds18) :
    SFact.Holds W (Bracket.fact (3,5,6) true) := by
  apply box_sign S hbox (3,5,6) true [((1),[7]), ((1),[5, 6]), ((-1),[5]), ((-1),[3, 6])] (-68044038783/250000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds20 : List SFact := (Bracket.fact (3,6,8) false) :: holds19

theorem infer20 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds19) :
    SFact.Holds W (Bracket.fact (3,6,8) false) := by
  apply box_sign S hbox (3,6,8) false [((1),[6, 11]), ((-1),[3, 6]), ((-1),[11]), ((-1),[7, 10]), ((1),[7]), ((1),[3, 10])] (-64367430389/500000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds21 : List SFact := (Bracket.fact (4,6,7) true) :: holds20

theorem infer21 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds20) :
    SFact.Holds W (Bracket.fact (4,6,7) true) := by
  apply box_sign S hbox (4,6,7) true [((-1),[6, 9]), ((1),[6]), ((1),[4, 9]), ((1),[7, 8]), ((-1),[4, 7]), ((-1),[8])] (66300123007/1000000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds22 : List SFact := (Bracket.fact (4,6,8) false) :: holds21

theorem infer22 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds21) :
    SFact.Holds W (Bracket.fact (4,6,8) false) := by
  apply box_sign S hbox (4,6,8) false [((1),[6, 11]), ((-1),[6]), ((-1),[4, 11]), ((-1),[7, 10]), ((1),[4, 7]), ((1),[10])] (-3663010231/125000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds23 : List SFact := (Bracket.fact (4,6,9) true) :: holds22

theorem infer23 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds22) :
    SFact.Holds W (Bracket.fact (4,6,9) true) := by
  apply box_sign S hbox (4,6,9) true [((-1),[6, 13]), ((1),[6]), ((1),[4, 13]), ((1),[7, 12]), ((-1),[4, 7]), ((-1),[12])] (-123361822267/1000000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds24 : List SFact := (Bracket.fact (5,6,7) true) :: holds23

theorem infer24 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds23) :
    SFact.Holds W (Bracket.fact (5,6,7) true) := by
  apply box_sign S hbox (5,6,7) true [((-1),[6, 9]), ((1),[5, 6]), ((1),[7, 8]), ((-1),[5, 8])] (23454689687/1000000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds25 : List SFact := (Bracket.fact (5,6,8) true) :: holds24

theorem infer25 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds24) :
    SFact.Holds W (Bracket.fact (5,6,8) true) := by
  apply box_sign S hbox (5,6,8) true [((-1),[6, 11]), ((1),[5, 6]), ((1),[7, 10]), ((-1),[5, 10])] (35587352911/500000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds26 : List SFact := (Bracket.fact (5,6,9) true) :: holds25

theorem infer26 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds25) :
    SFact.Holds W (Bracket.fact (5,6,9) true) := by
  apply box_sign S hbox (5,6,9) true [((-1),[6, 13]), ((1),[5, 6]), ((1),[7, 12]), ((-1),[5, 12])] (79875766653/1000000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds27 : List SFact := (Bracket.fact (6,7,9) false) :: holds26

theorem infer27 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds26) :
    SFact.Holds W (Bracket.fact (6,7,9) false) := by
  apply box_sign S hbox (6,7,9) false [((1),[8, 13]), ((-1),[7, 8]), ((-1),[6, 13]), ((-1),[9, 12]), ((1),[6, 9]), ((1),[7, 12])] (57523230881/1000000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds28 : List SFact := (Bracket.fact (6,8,9) false) :: holds27

theorem infer28 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds27) :
    SFact.Holds W (Bracket.fact (6,8,9) false) := by
  apply box_sign S hbox (6,8,9) false [((1),[10, 13]), ((-1),[7, 10]), ((-1),[6, 13]), ((-1),[11, 12]), ((1),[6, 11]), ((1),[7, 12])] (49093502811/1000000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds29 : List SFact := (Bracket.fact (6,8,2) false) :: holds28

theorem infer29 (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) holds28) :
    SFact.Holds W (Bracket.fact (6,8,2) false) := by
  have hOut : ¬ InTriangle (W 2) (W 5) (W 6) (W 8) :=
    S.vertex_not_in_triangle 2 5 6 8 (by decide) (by decide) (by decide)
  have hne := S.domain.nonzero (a := 6) (b := 8) (c := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (6,8,2) false
  change sarea (W 6) (W 8) (W 2) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨(Bracket.read_sound hs (b := (5,6,2)) (sg := true) (by decide +kernel)), hp, (Bracket.read_sound hs (b := (8,5,2)) (sg := true) (by decide +kernel))⟩

def holds30 : List SFact := (Bracket.fact (1,5,6) false) :: holds29

theorem infer30 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds29) :
    SFact.Holds W (Bracket.fact (1,5,6) false) := by
  have hOut : ¬ InTriangle (W 6) (W 0) (W 1) (W 5) :=
    by
      intro hi
      have hp : ∀ j ∈ ([6] : List ℕ), InsideTriangle (W j) (W 0) (W 1) (W 5) := by
        simp only [List.forall_mem_cons]
        exact ⟨Or.inl hi, List.forall_mem_nil _⟩
      have hc := S.domain.triangle_cost (a := 0) (b := 1) (c := 5)
        (by decide) (by simp) (by decide) hp
      rw [abs_of_pos (inTri_pos hi)] at hc
      have hu := box_seed hbox hs (0,1,5) true false
          [((1),[1, 5]), ((-1),[0, 1])] (124918428763/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at hu
      rw [← signed_areaVars_index (0,1,5) true hs
        (by decide) (by decide +kernel)] at hu
      norm_num [triangleCost,OneCorner.Pentagon.σ,sgArea,Bracket.eval,pointAt,cloud,sarea] at hc hu
      linarith only [hc,hu]
  have hne := S.domain.nonzero (a := 1) (b := 5) (c := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (1,5,6) false
  change sarea (W 1) (W 5) (W 6) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨(Bracket.read_sound hs (b := (0,1,6)) (sg := true) (by decide +kernel)), hp, (Bracket.read_sound hs (b := (5,0,6)) (sg := true) (by decide +kernel))⟩

def holds31 : List SFact := (Bracket.fact (9,0,6) true) :: holds30

theorem infer31 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds30) :
    SFact.Holds W (Bracket.fact (9,0,6) true) := by
  have hOut : ¬ InTriangle (W 6) (W 0) (W 9) (W 5) :=
    by
      intro hi
      have hp : ∀ j ∈ ([7, 6] : List ℕ), InsideTriangle (W j) (W 0) (W 9) (W 5) := by
        simp only [List.forall_mem_cons]
        exact ⟨Or.inl ⟨(Bracket.read_sound hs (b := (0,9,7)) (sg := true) (by decide +kernel)), (Bracket.read_sound hs (b := (9,5,7)) (sg := true) (by decide +kernel)), (Bracket.read_sound hs (b := (5,0,7)) (sg := true) (by decide +kernel))⟩, Or.inl hi, List.forall_mem_nil _⟩
      have hc := S.domain.triangle_cost (a := 0) (b := 9) (c := 5)
        (by decide) (by simp) (by decide) hp
      rw [abs_of_pos (inTri_pos hi)] at hc
      have hu := box_seed hbox hs (0,5,9) false false
          [((1),[5, 12]), ((-1),[0, 12])] (620833/1000000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at hu
      rw [← signed_areaVars_index (0,5,9) false hs
        (by decide) (by decide +kernel)] at hu
      norm_num [triangleCost,OneCorner.Pentagon.σ,sgArea,Bracket.eval,pointAt,cloud,sarea] at hc hu
      linarith only [hc,hu]
  have hne := S.domain.nonzero (a := 0) (b := 9) (c := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (0,9,6) false
  change sarea (W 0) (W 9) (W 6) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨hp, (Bracket.read_sound hs (b := (9,5,6)) (sg := true) (by decide +kernel)), (Bracket.read_sound hs (b := (5,0,6)) (sg := true) (by decide +kernel))⟩

def holds32 : List SFact := (Bracket.fact (1,6,7) false) :: holds31

theorem infer32  (hs : AllHold (SFact.Holds W) holds31) :
    SFact.Holds W (Bracket.fact (1,6,7) false) := by
  exact Plucker.infer_sound hs (p := ⟨1,0,3,6,7⟩) (by decide +kernel)

def holds33 : List SFact := (Bracket.fact (3,6,7) true) :: holds32

theorem infer33  (hs : AllHold (SFact.Holds W) holds32) :
    SFact.Holds W (Bracket.fact (3,6,7) true) := by
  exact Plucker.infer_sound hs (p := ⟨3,0,1,6,7⟩) (by decide +kernel)

theorem signs_hold (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V')
    (hbox : box.Holds (physical a h b c e f X)) (ht0 : AllHold (SFact.Holds W) holds0) :
    AllHold (SFact.Holds W) facts := by
  have ht1 := add_fact (infer1 S hc ht0) ht0
  have ht2 := add_fact (infer2 S hc ht1) ht1
  have ht3 := add_fact (infer3 S hc ht2) ht2
  have ht4 := add_fact (infer4 S hc ht3) ht3
  have ht5 := add_fact (infer5 S hc ht4) ht4
  have ht6 := add_fact (infer6 S hc ht5) ht5
  have ht7 := add_fact (infer7 S hc ht6) ht6
  have ht8 := add_fact (infer8 S hc ht7) ht7
  have ht9 := add_fact (infer9 S hc ht8) ht8
  have ht10 := add_fact (infer10 S hc ht9) ht9
  have ht11 := add_fact (infer11 S hc ht10) ht10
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
  have ht30 := add_fact (infer30 S hbox ht29) ht29
  have ht31 := add_fact (infer31 S hbox ht30) ht30
  have ht32 := add_fact (infer32 ht31) ht31
  have ht33 := add_fact (infer33 ht32) ht32
  have hall : facts.all (holds33.contains) = true := by decide +kernel
  intro f hf
  exact ht33 f (List.contains_iff_mem.mp (List.all_eq_true.mp hall f hf))

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhlpStage1.Signs
