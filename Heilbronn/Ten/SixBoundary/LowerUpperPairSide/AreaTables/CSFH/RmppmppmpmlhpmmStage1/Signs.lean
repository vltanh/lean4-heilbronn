module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhpmmStage1
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.RegionFacts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ArcCapacity
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.Extrema
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.InitialSigns
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.JointRegions

/-! The sign deductions for CS_FH/rmppmppmpmLHpmm-1 in the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhpmmStage1.Signs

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

def holds0 : List SFact := baseSigns ++ signsCSFH ++ [Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (0,4,6) true, Bracket.fact (1,5,6) false, Bracket.fact (6,7,9) false]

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

def holds2 : List SFact := (Bracket.fact (0,2,6) true) :: holds1

theorem infer2 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds1) :
    SFact.Holds W (Bracket.fact (0,2,6) true) := by
  exact S.joint_deduction hc hs (Bracket.fact (0,2,6) true) (by decide +kernel)

def holds3 : List SFact := (Bracket.fact (0,6,9) false) :: holds2

theorem infer3 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds2) :
    SFact.Holds W (Bracket.fact (0,6,9) false) := by
  exact S.joint_deduction hc hs (Bracket.fact (0,6,9) false) (by decide +kernel)

def holds4 : List SFact := (Bracket.fact (0,3,6) true) :: holds3

theorem infer4 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds3) :
    SFact.Holds W (Bracket.fact (0,3,6) true) := by
  exact S.joint_deduction hc hs (Bracket.fact (0,3,6) true) (by decide +kernel)

def holds5 : List SFact := (Bracket.fact (1,6,9) false) :: holds4

theorem infer5 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds4) :
    SFact.Holds W (Bracket.fact (1,6,9) false) := by
  exact S.joint_deduction hc hs (Bracket.fact (1,6,9) false) (by decide +kernel)

def holds6 : List SFact := (Bracket.fact (1,4,6) true) :: holds5

theorem infer6 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds5) :
    SFact.Holds W (Bracket.fact (1,4,6) true) := by
  exact S.joint_deduction hc hs (Bracket.fact (1,4,6) true) (by decide +kernel)

def holds7 : List SFact := (Bracket.fact (2,4,6) true) :: holds6

theorem infer7 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds6) :
    SFact.Holds W (Bracket.fact (2,4,6) true) := by
  exact S.joint_deduction hc hs (Bracket.fact (2,4,6) true) (by decide +kernel)

def holds8 : List SFact := (Bracket.fact (4,6,9) true) :: holds7

theorem infer8 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds7) :
    SFact.Holds W (Bracket.fact (4,6,9) true) := by
  exact S.joint_deduction hc hs (Bracket.fact (4,6,9) true) (by decide +kernel)

def holds9 : List SFact := (Bracket.fact (0,4,7) false) :: holds8

theorem infer9 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds8) :
    SFact.Holds W (Bracket.fact (0,4,7) false) := by
  exact S.joint_deduction hc hs (Bracket.fact (0,4,7) false) (by decide +kernel)

def holds10 : List SFact := (Bracket.fact (1,4,7) false) :: holds9

theorem infer10 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds9) :
    SFact.Holds W (Bracket.fact (1,4,7) false) := by
  exact S.joint_deduction hc hs (Bracket.fact (1,4,7) false) (by decide +kernel)

def holds11 : List SFact := (Bracket.fact (3,5,7) true) :: holds10

theorem infer11 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds10) :
    SFact.Holds W (Bracket.fact (3,5,7) true) := by
  exact S.joint_deduction hc hs (Bracket.fact (3,5,7) true) (by decide +kernel)

def holds12 : List SFact := (Bracket.fact (1,3,8) true) :: holds11

theorem infer12 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds11) :
    SFact.Holds W (Bracket.fact (1,3,8) true) := by
  exact S.joint_deduction hc hs (Bracket.fact (1,3,8) true) (by decide +kernel)

def holds13 : List SFact := (Bracket.fact (0,8,9) false) :: holds12

theorem infer13 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds12) :
    SFact.Holds W (Bracket.fact (0,8,9) false) := by
  exact S.joint_deduction hc hs (Bracket.fact (0,8,9) false) (by decide +kernel)

def holds14 : List SFact := (Bracket.fact (1,8,9) false) :: holds13

theorem infer14 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds13) :
    SFact.Holds W (Bracket.fact (1,8,9) false) := by
  exact S.joint_deduction hc hs (Bracket.fact (1,8,9) false) (by decide +kernel)

def holds15 : List SFact := (Bracket.fact (1,4,8) true) :: holds14

theorem infer15 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds14) :
    SFact.Holds W (Bracket.fact (1,4,8) true) := by
  exact S.joint_deduction hc hs (Bracket.fact (1,4,8) true) (by decide +kernel)

def holds16 : List SFact := (Bracket.fact (2,4,8) true) :: holds15

theorem infer16 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds15) :
    SFact.Holds W (Bracket.fact (2,4,8) true) := by
  exact S.joint_deduction hc hs (Bracket.fact (2,4,8) true) (by decide +kernel)

def holds17 : List SFact := (Bracket.fact (6,7,8) true) :: holds16

theorem infer17 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds16) :
    SFact.Holds W (Bracket.fact (6,7,8) true) := by
  exact S.joint_deduction hc hs (Bracket.fact (6,7,8) true) (by decide +kernel)

def holds18 : List SFact := (Bracket.fact (0,6,7) false) :: holds17

theorem infer18 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds17) :
    SFact.Holds W (Bracket.fact (0,6,7) false) := by
  apply box_sign S hbox (0,6,7) false [((1),[6, 9]), ((-1),[0, 6]), ((-1),[7, 8]), ((1),[0, 8])] (-3859592393/62500000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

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
  have ht12 := add_fact (infer12 S hc ht11) ht11
  have ht13 := add_fact (infer13 S hc ht12) ht12
  have ht14 := add_fact (infer14 S hc ht13) ht13
  have ht15 := add_fact (infer15 S hc ht14) ht14
  have ht16 := add_fact (infer16 S hc ht15) ht15
  have ht17 := add_fact (infer17 S hc ht16) ht16
  have ht18 := add_fact (infer18 S hbox ht17) ht17
  have hall : facts.all (holds18.contains) = true := by decide +kernel
  intro f hf
  exact ht18 f (List.contains_iff_mem.mp (List.all_eq_true.mp hall f hf))

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhpmmStage1.Signs
