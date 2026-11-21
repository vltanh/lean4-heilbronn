module

public import Heilbronn.Ten.Certificate
meta import Heilbronn.Common.DataReader

/-!
# Polynomial rows for an opposite side point and a central point

The three ledgers and factors come from C1_SIDE_PAIR_OPPOSITE_CENTRAL.md.
The factors retain their printed coordinate intervals and multipliers.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.SidePairOppositeCentral

open Cert Expr

def threshold : ℚ := 93 / 1000

def low : ℕ → ℚ
  | 0 | 2 => 71 / 100
  | 1 | 3 => 45 / 100
  | 4 | 6 | 12 => 117 / 1000
  | 5 | 7 | 9 => 166 / 1000
  | 8 => 947 / 1000
  | 10 => 711 / 1000
  | 11 => 219 / 1000
  | 13 => 943 / 1000
  | _ => 0

def high (lowerPoint : Bool) : ℕ → ℚ
  | 0 | 2 => 79 / 100
  | 1 | 3 => 56 / 100
  | 4 => if lowerPoint then 443 / 1000 else 907 / 1000
  | 5 => if lowerPoint then 624 / 1000 else 907 / 1000
  | 6 | 7 => 907 / 1000
  | 9 => 283 / 1000
  | 10 => 89 / 100
  | 11 => 466 / 1000
  | 12 => 24 / 100
  | _ => 1

def Box (lowerPoint : Bool) (x : ℕ → ℝ) : Prop :=
  ∀ i, (low i : ℝ) ≤ x i ∧ x i ≤ (high lowerPoint i : ℝ)

private theorem low_lt_high (lowerPoint : Bool) (i : ℕ) : low i < high lowerPoint i := by
  cases lowerPoint <;>
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    norm_num [low, high]

def coord (lowerPoint : Bool) (i : ℕ) : Expr :=
  k (low i) + k (high lowerPoint i - low i) * v i

def unitCoordinates (lowerPoint : Bool) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  (x i - (low i : ℝ)) / ((high lowerPoint i : ℝ) - (low i : ℝ))

theorem unitCoordinates_mem {lowerPoint : Bool} {x : ℕ → ℝ} (h : Box lowerPoint x) (i : ℕ) :
    0 ≤ unitCoordinates lowerPoint x i ∧ unitCoordinates lowerPoint x i ≤ 1 := by
  have hd : (0 : ℝ) < (high lowerPoint i : ℝ) - (low i : ℝ) :=
    sub_pos.mpr (by exact_mod_cast low_lt_high lowerPoint i)
  refine ⟨div_nonneg (sub_nonneg.mpr (h i).1) hd.le, (div_le_iff₀ hd).2 ?_⟩
  linarith only [(h i).2]

@[simp] theorem eval_coord (lowerPoint : Bool) (x : ℕ → ℝ) (i : ℕ) :
    (coord lowerPoint i).eval (unitCoordinates lowerPoint x) = x i := by
  have hd : (high lowerPoint i : ℝ) - (low i : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast ne_of_gt (low_lt_high lowerPoint i))
  simp only [coord, eval_plus, eval_times, eval_k, eval_v, Rat.cast_sub, unitCoordinates]
  field_simp
  ring

def point (lowerPoint : Bool) : ℕ → Expr × Expr
  | 0 => (0, 0)
  | 1 => (0, coord lowerPoint 0)
  | 2 => (coord lowerPoint 1, 0)
  | 3 => (1, coord lowerPoint 2)
  | 4 => (coord lowerPoint 3, 1)
  | 5 => (coord lowerPoint 4, coord lowerPoint 5)
  | 6 => (coord lowerPoint 6, coord lowerPoint 7)
  | 7 => (coord lowerPoint 8, coord lowerPoint 9)
  | 8 => (coord lowerPoint 10, coord lowerPoint 11)
  | 9 => (coord lowerPoint 12, coord lowerPoint 13)
  | _ => (0, 0)

/-- The actual point given by the unscaled coordinate list. -/
def physicalPoint (x : ℕ → ℝ) : ℕ → Point
  | 0 => (0, 0)
  | 1 => (0, x 0)
  | 2 => (x 1, 0)
  | 3 => (1, x 2)
  | 4 => (x 3, 1)
  | 5 => (x 4, x 5)
  | 6 => (x 6, x 7)
  | 7 => (x 8, x 9)
  | 8 => (x 10, x 11)
  | 9 => (x 12, x 13)
  | _ => (0, 0)

theorem eval_point (lowerPoint : Bool) (x : ℕ → ℝ) (i : ℕ) :
    ((point lowerPoint i).1.eval (unitCoordinates lowerPoint x),
      (point lowerPoint i).2.eval (unitCoordinates lowerPoint x)) = physicalPoint x i := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    simp [point, physicalPoint]

def tri (lowerPoint : Bool) (a b c : ℕ) : Expr :=
  esarea (point lowerPoint a) (point lowerPoint b) (point lowerPoint c)

@[simp] theorem eval_tri (lowerPoint : Bool) (x : ℕ → ℝ) (a b c : ℕ) :
    (tri lowerPoint a b c).eval (unitCoordinates lowerPoint x) =
      sarea (physicalPoint x a) (physicalPoint x b) (physicalPoint x c) := by
  unfold tri
  rw [eval_esarea, eval_point, eval_point, eval_point]

def signedFactor (lowerPoint positive : Bool) (a b c : ℕ) : Expr :=
  (if positive then tri lowerPoint a b c else 0 - tri lowerPoint a b c) - k threshold

def affineFactor (lowerPoint : Bool) (i : ℕ) : Expr :=
  if i < 28 then
    if i % 2 = 0 then coord lowerPoint (i / 2) - k (low (i / 2))
    else k (high lowerPoint (i / 2)) - coord lowerPoint (i / 2)
  else
    match i with
    | 28 => coord lowerPoint 0 - coord lowerPoint 2
    | 29 => coord lowerPoint 1 - coord lowerPoint 3
    | 30 => 4 * coord lowerPoint 10 - 2 * coord lowerPoint 1 - 1 - coord lowerPoint 8
    | 31 => 2 + coord lowerPoint 1 + coord lowerPoint 8 - 4 * coord lowerPoint 10
    | 32 => 4 * coord lowerPoint 11 - coord lowerPoint 2 - coord lowerPoint 9
    | 33 => 2 * coord lowerPoint 2 + coord lowerPoint 9 - 4 * coord lowerPoint 11
    | _ => 0

def leftSupportFactor (lowerPoint : Bool) : Expr :=
  coord lowerPoint 3 * coord lowerPoint 0 * (1 - coord lowerPoint 0) - k threshold

set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- The 63 factors in the published row C0. -/
def factorsC0 (lowerPoint : Bool := false) : List Expr := [
  signedFactor lowerPoint true 2 7 8, -- +CPQ
  signedFactor lowerPoint true 3 4 9, -- +DFR
  signedFactor lowerPoint true 1 2 6, -- +HCZ
  signedFactor lowerPoint true 1 4 9, -- +HFR
  signedFactor lowerPoint true 1 6 9, -- +HZR
  signedFactor lowerPoint true 0 2 4, -- +OCF
  signedFactor lowerPoint true 0 2 7, -- +OCP
  signedFactor lowerPoint true 0 4 6, -- +OFZ
  signedFactor lowerPoint true 0 7 8, -- +OPQ
  signedFactor lowerPoint false 2 3 8, -- -CDQ
  signedFactor lowerPoint false 3 7 8, -- -DPQ
  signedFactor lowerPoint false 1 4 6, -- -HFZ
  signedFactor lowerPoint false 0 1 3, -- -OHD
  signedFactor lowerPoint false 0 1 9, -- -OHR
  signedFactor lowerPoint false 0 1 6, -- -OHZ
  signedFactor lowerPoint false 0 6 8, -- -OZQ
  (0 - tri lowerPoint 2 3 7 - k (3 * threshold)), -- C_CDP_Q
  affineFactor lowerPoint 0, -- L0
  affineFactor lowerPoint 1, -- L1
  affineFactor lowerPoint 12, -- L12
  affineFactor lowerPoint 13, -- L13
  affineFactor lowerPoint 14, -- L14
  affineFactor lowerPoint 15, -- L15
  affineFactor lowerPoint 16, -- L16
  affineFactor lowerPoint 17, -- L17
  affineFactor lowerPoint 18, -- L18
  affineFactor lowerPoint 19, -- L19
  affineFactor lowerPoint 2, -- L2
  affineFactor lowerPoint 20, -- L20
  affineFactor lowerPoint 21, -- L21
  affineFactor lowerPoint 22, -- L22
  affineFactor lowerPoint 23, -- L23
  affineFactor lowerPoint 24, -- L24
  affineFactor lowerPoint 25, -- L25
  affineFactor lowerPoint 26, -- L26
  affineFactor lowerPoint 27, -- L27
  affineFactor lowerPoint 28, -- L28
  affineFactor lowerPoint 29, -- L29
  affineFactor lowerPoint 3, -- L3
  affineFactor lowerPoint 30, -- L30
  affineFactor lowerPoint 31, -- L31
  affineFactor lowerPoint 32, -- L32
  affineFactor lowerPoint 33, -- L33
  affineFactor lowerPoint 4, -- L4
  affineFactor lowerPoint 5, -- L5
  affineFactor lowerPoint 6, -- L6
  affineFactor lowerPoint 7, -- L7
  (coord lowerPoint 3 - coord lowerPoint 12 - k threshold), -- LX_R
  (coord lowerPoint 13 - coord lowerPoint 0 - k threshold), -- LY_R
  (k (35433 / 100000) * tri lowerPoint 3 4 2 - k (9 * threshold) * (tri lowerPoint 3 4 7 - tri lowerPoint 3 2 7)), -- QS_DFCP_YQ_Y_box_9
  (k (18737 / 50000) * tri lowerPoint 3 4 0 - k ((29 / 5) * threshold) * (tri lowerPoint 3 4 8 - tri lowerPoint 3 0 8)), -- QS_DFOQ_Y_Y_box_29/5
  (k (91693 / 100000) * tri lowerPoint 3 9 7 - k ((149 / 20) * threshold) * (tri lowerPoint 3 9 7 - tri lowerPoint 3 0 7)), -- QS_DROP_Q_X_box_149/20
  (k (443 / 1000) * tri lowerPoint 4 9 1 - k ((149 / 20) * threshold) * (tri lowerPoint 4 9 0 - tri lowerPoint 4 1 0)), -- QS_FRHO_Z_Y_box_149/20
  (k (443 / 1000) * tri lowerPoint 0 4 1 - k ((29 / 5) * threshold) * (tri lowerPoint 0 4 1 - tri lowerPoint 0 9 1)), -- QS_OFRH_Z_X_box_29/5
  (k (79 / 100) * tri lowerPoint 0 7 3 - k ((29 / 5) * threshold) * (tri lowerPoint 0 7 1 - tri lowerPoint 0 3 1)), -- QS_OPDH_Q_Y_box_29/5
  (k (429 / 1250) * tri lowerPoint 7 3 6 - k ((29 / 5) * threshold) * (tri lowerPoint 7 3 2 - tri lowerPoint 7 6 2)), -- QS_PDZC_Q_Y_box_29/5
  (k (12847 / 100000) * tri lowerPoint 9 1 2 - k ((149 / 20) * threshold) * (tri lowerPoint 9 1 4 - tri lowerPoint 9 2 4)), -- QS_RHCF_Z_Y_box_149/20
  (tri lowerPoint 2 7 3 + tri lowerPoint 2 3 4 - k (93 / 125)), -- Q_CPDF_YQ
  (tri lowerPoint 0 4 9 + tri lowerPoint 0 9 1 - k (449 / 1000)), -- Q_OFRH_Z
  (coord lowerPoint 8 - coord lowerPoint 1 - k threshold), -- RX_P
  (coord lowerPoint 10 - coord lowerPoint 1 - k threshold), -- RX_Q
  (coord lowerPoint 2 - coord lowerPoint 9 - k threshold), -- RY_P
  (coord lowerPoint 2 - coord lowerPoint 11 - k threshold)] -- RY_Q

private def weightsC0 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/OneCorner/SidePairOppositeCentral/C0.txt"

/-- The 224 weighted products in row C0 contradict their factor signs. -/
theorem rowC0_false (x : ℕ → ℝ) (hx : Box false x)
    (h : ∀ e ∈ factorsC0 false, 0 ≤ e.eval (unitCoordinates false x)) : False :=
  TableCertificate.row_false (factorsC0 false) weightsC0 (by decide +kernel)
    (unitCoordinates false x) (unitCoordinates_mem hx) h

/-- The 68 factors in the published row C1m. -/
def factorsC1m (lowerPoint : Bool := true) : List Expr := [
  signedFactor lowerPoint true 2 7 8, -- +CPQ
  signedFactor lowerPoint true 1 4 9, -- +HFR
  signedFactor lowerPoint true 1 7 9, -- +HPR
  signedFactor lowerPoint true 0 2 7, -- +OCP
  signedFactor lowerPoint true 0 7 8, -- +OPQ
  signedFactor lowerPoint false 2 3 8, -- -CDQ
  signedFactor lowerPoint false 2 5 8, -- -CYQ
  signedFactor lowerPoint false 3 7 8, -- -DPQ
  signedFactor lowerPoint false 4 7 8, -- -FPQ
  signedFactor lowerPoint false 1 4 5, -- -HFY
  signedFactor lowerPoint false 1 7 8, -- -HPQ
  signedFactor lowerPoint false 0 1 3, -- -OHD
  (coord lowerPoint 8 - k (347 / 500)), -- DROP_OHP_YQ
  (coord lowerPoint 10 - k (279 / 1000)), -- DROP_OHQ_Y
  affineFactor lowerPoint 0, -- L0
  affineFactor lowerPoint 1, -- L1
  affineFactor lowerPoint 10, -- L10
  affineFactor lowerPoint 11, -- L11
  affineFactor lowerPoint 12, -- L12
  affineFactor lowerPoint 13, -- L13
  affineFactor lowerPoint 16, -- L16
  affineFactor lowerPoint 17, -- L17
  affineFactor lowerPoint 18, -- L18
  affineFactor lowerPoint 19, -- L19
  affineFactor lowerPoint 2, -- L2
  affineFactor lowerPoint 20, -- L20
  affineFactor lowerPoint 21, -- L21
  affineFactor lowerPoint 22, -- L22
  affineFactor lowerPoint 23, -- L23
  affineFactor lowerPoint 24, -- L24
  affineFactor lowerPoint 27, -- L27
  affineFactor lowerPoint 28, -- L28
  affineFactor lowerPoint 29, -- L29
  affineFactor lowerPoint 3, -- L3
  affineFactor lowerPoint 30, -- L30
  affineFactor lowerPoint 31, -- L31
  affineFactor lowerPoint 32, -- L32
  affineFactor lowerPoint 33, -- L33
  affineFactor lowerPoint 4, -- L4
  affineFactor lowerPoint 5, -- L5
  affineFactor lowerPoint 6, -- L6
  affineFactor lowerPoint 7, -- L7
  affineFactor lowerPoint 8, -- L8
  affineFactor lowerPoint 9, -- L9
  leftSupportFactor lowerPoint, -- LEFTSUP
  (coord lowerPoint 3 - coord lowerPoint 12 - k threshold), -- LX_R
  (coord lowerPoint 13 - coord lowerPoint 0 - k threshold), -- LY_R
  (k (11 / 20) * tri lowerPoint 2 3 1 - k ((29 / 5) * threshold) * (tri lowerPoint 2 3 1 - tri lowerPoint 2 4 1)), -- QS_CDFH_Z_X_box_29/5
  (k (81307 / 100000) * tri lowerPoint 2 3 0 - k (12 * threshold) * (tri lowerPoint 2 3 0 - tri lowerPoint 2 9 0)), -- QS_CDRO_Y_X_box_12
  (k (11 / 20) * tri lowerPoint 2 7 3 - k ((29 / 5) * threshold) * (tri lowerPoint 2 7 4 - tri lowerPoint 2 3 4)), -- QS_CPDF_Q_Y_box_29/5
  (k (11237 / 20000) * tri lowerPoint 2 7 3 - k ((29 / 5) * threshold) * (tri lowerPoint 2 7 1 - tri lowerPoint 2 3 1)), -- QS_CPDH_Q_Y_box_29/5
  (k (593089 / 1000000) * tri lowerPoint 2 7 3 - k ((29 / 5) * threshold) * (tri lowerPoint 2 7 6 - tri lowerPoint 2 3 6)), -- QS_CPDZ_Q_Y_box_29/5
  (k (11237 / 20000) * tri lowerPoint 2 7 9 - k ((29 / 5) * threshold) * (tri lowerPoint 2 7 1 - tri lowerPoint 2 9 1)), -- QS_CPRH_Q_Y_box_29/5
  (k (1631 / 6250) * tri lowerPoint 2 8 1 - k (12 * threshold) * (tri lowerPoint 2 8 0 - tri lowerPoint 2 1 0)), -- QS_CQHO_Y_Y_box_12
  (k (29 / 100) * tri lowerPoint 3 4 8 - k ((29 / 5) * threshold) * (tri lowerPoint 3 4 8 - tri lowerPoint 3 1 8)), -- QS_DFHQ_Z_X_box_29/5
  (k (62453 / 100000) * tri lowerPoint 3 5 7 - k ((149 / 20) * threshold) * (tri lowerPoint 3 5 7 - tri lowerPoint 3 2 7)), -- QS_DYCP_Q_X_box_149/20
  (k (2381 / 3125) * tri lowerPoint 3 6 7 - k (12 * threshold) * (tri lowerPoint 3 6 7 - tri lowerPoint 3 2 7)), -- QS_DZCP_Q_X_box_12
  (k 1 * tri lowerPoint 4 0 7 - k ((149 / 20) * threshold) * (tri lowerPoint 4 0 7 - tri lowerPoint 4 2 7)), -- QS_FOCP_Q_X_yF_149/20
  (k (553 / 1250) * tri lowerPoint 0 2 7 - k (12 * threshold) * (tri lowerPoint 0 2 3 - tri lowerPoint 0 7 3)), -- QS_OCPD_Q_Y_box_12
  (k (34437 / 62500) * tri lowerPoint 7 3 2 - k ((29 / 5) * threshold) * (tri lowerPoint 7 3 2 - tri lowerPoint 7 5 2)), -- QS_PDYC_Q_X_box_29/5
  (k (7031 / 10000) * tri lowerPoint 8 1 2 - k ((149 / 20) * threshold) * (tri lowerPoint 8 1 2 - tri lowerPoint 8 0 2)), -- QS_QHOC_Y_X_box_149/20
  (k (443 / 1000) * tri lowerPoint 9 0 8 - k ((29 / 5) * threshold) * (tri lowerPoint 9 0 4 - tri lowerPoint 9 8 4)), -- QS_ROQF_Y_Y_box_29/5
  (k (62453 / 100000) * tri lowerPoint 5 2 7 - k ((149 / 20) * threshold) * (tri lowerPoint 5 2 3 - tri lowerPoint 5 7 3)), -- QS_YCPD_Q_Y_box_149/20
  (tri lowerPoint 0 2 8 + tri lowerPoint 0 8 1 - k (449 / 1000)), -- Q_OCQH_Y
  (coord lowerPoint 8 - coord lowerPoint 1 - k threshold), -- RX_P
  (coord lowerPoint 10 - coord lowerPoint 1 - k threshold), -- RX_Q
  (coord lowerPoint 2 - coord lowerPoint 9 - k threshold), -- RY_P
  (coord lowerPoint 2 - coord lowerPoint 11 - k threshold)] -- RY_Q

private def weightsC1m : List (ℤ × List ℕ) :=
  term_rows% "../../Data/OneCorner/SidePairOppositeCentral/C1m.txt"

/-- The 143 weighted products in row C1m contradict their factor signs. -/
theorem rowC1m_false (x : ℕ → ℝ) (hx : Box true x)
    (h : ∀ e ∈ factorsC1m true, 0 ≤ e.eval (unitCoordinates true x)) : False :=
  TableCertificate.row_false (factorsC1m true) weightsC1m (by decide +kernel)
    (unitCoordinates true x) (unitCoordinates_mem hx) h

/-- The 42 factors in the published row C1p. -/
def factorsC1p (lowerPoint : Bool := true) : List Expr := [
  signedFactor lowerPoint true 3 4 9, -- +DFR
  signedFactor lowerPoint true 1 4 9, -- +HFR
  signedFactor lowerPoint true 1 7 8, -- +HPQ
  signedFactor lowerPoint true 0 2 4, -- +OCF
  signedFactor lowerPoint true 0 2 7, -- +OCP
  signedFactor lowerPoint false 2 3 8, -- -CDQ
  signedFactor lowerPoint false 3 7 8, -- -DPQ
  signedFactor lowerPoint false 0 1 3, -- -OHD
  signedFactor lowerPoint false 0 1 9, -- -OHR
  (coord lowerPoint 10 - k (279 / 1000)), -- DROP_OHQ_Y
  affineFactor lowerPoint 0, -- L0
  affineFactor lowerPoint 1, -- L1
  affineFactor lowerPoint 14, -- L14
  affineFactor lowerPoint 15, -- L15
  affineFactor lowerPoint 16, -- L16
  affineFactor lowerPoint 17, -- L17
  affineFactor lowerPoint 18, -- L18
  affineFactor lowerPoint 19, -- L19
  affineFactor lowerPoint 2, -- L2
  affineFactor lowerPoint 20, -- L20
  affineFactor lowerPoint 21, -- L21
  affineFactor lowerPoint 22, -- L22
  affineFactor lowerPoint 23, -- L23
  affineFactor lowerPoint 24, -- L24
  affineFactor lowerPoint 25, -- L25
  affineFactor lowerPoint 27, -- L27
  affineFactor lowerPoint 28, -- L28
  affineFactor lowerPoint 29, -- L29
  affineFactor lowerPoint 3, -- L3
  affineFactor lowerPoint 30, -- L30
  affineFactor lowerPoint 31, -- L31
  affineFactor lowerPoint 32, -- L32
  affineFactor lowerPoint 33, -- L33
  affineFactor lowerPoint 4, -- L4
  affineFactor lowerPoint 5, -- L5
  affineFactor lowerPoint 6, -- L6
  affineFactor lowerPoint 7, -- L7
  (coord lowerPoint 3 - coord lowerPoint 12 - k threshold), -- LX_R
  (coord lowerPoint 13 - coord lowerPoint 0 - k threshold), -- LY_R
  (coord lowerPoint 10 - coord lowerPoint 1 - k threshold), -- RX_Q
  (coord lowerPoint 2 - coord lowerPoint 9 - k threshold), -- RY_P
  (coord lowerPoint 2 - coord lowerPoint 11 - k threshold)] -- RY_Q

private def weightsC1p : List (ℤ × List ℕ) :=
  term_rows% "../../Data/OneCorner/SidePairOppositeCentral/C1p.txt"

/-- The 87 weighted products in row C1p contradict their factor signs. -/
theorem rowC1p_false (x : ℕ → ℝ) (hx : Box true x)
    (h : ∀ e ∈ factorsC1p true, 0 ≤ e.eval (unitCoordinates true x)) : False :=
  TableCertificate.row_false (factorsC1p true) weightsC1p (by decide +kernel)
    (unitCoordinates true x) (unitCoordinates_mem hx) h

end Heilbronn.Ten.OneCorner.SidePairOppositeCentral
