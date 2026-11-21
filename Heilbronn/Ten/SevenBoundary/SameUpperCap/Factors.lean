module

public import Heilbronn.Ten.Certificate

/-! Polynomial factors in the 11 physical coordinates of `N7_SAME_UPPER_CAP.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SameUpperCap

open Cert Cert.Expr

def σ : ℚ := 93 / 1000

def K : ℚ := 149 / 20

def ell : ℚ := 7347 / 69700

def eta : ℚ := 93 / 790

def fMin : ℚ := K * σ / (1 - eta)

def eMin : ℚ := eta + σ / (1 - fMin)

def hMax : ℚ := 1 - 3 * σ

def xMin : ℚ := σ / (hMax - eta)

def hMin : ℚ := 4 * σ / (1 - ell)

def gMax : ℚ := 1 - ell - 3 * σ / (1 - hMin)

def low : ℕ → ℚ
  | 0 => eta
  | 1 => xMin
  | 2 => fMin
  | 3 => eta
  | 4 => eMin
  | 5 => fMin
  | 6 => xMin
  | 7 => hMin
  | 8 => hMin + 3 * σ
  | 9 => xMin
  | 10 => hMin + σ
  | _ => 0

def high : ℕ → ℚ
  | 0 => 1 - K * σ
  | 1 | 2 | 5 | 9 => 1 - ell
  | 6 => gMax
  | 7 => hMax
  | _ => 1

theorem low_lt_high (i : ℕ) : low i < high i := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    norm_num [low, high, σ, K, ell, eta, fMin, eMin, hMax, xMin, hMin, gMax]

def coord (i : ℕ) : Expr := k (low i) + k (high i - low i) * v i

noncomputable def unitCoordinates (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  (z i - (low i : ℝ)) / ((high i : ℝ) - (low i : ℝ))

theorem unitCoordinates_mem {z : ℕ → ℝ}
    (h : ∀ i, (low i : ℝ) ≤ z i ∧ z i ≤ (high i : ℝ)) (i : ℕ) :
    0 ≤ unitCoordinates z i ∧ unitCoordinates z i ≤ 1 := by
  have hd : (0 : ℝ) < (high i : ℝ) - (low i : ℝ) :=
    sub_pos.mpr (by exact_mod_cast low_lt_high i)
  refine ⟨div_nonneg (sub_nonneg.mpr (h i).1) hd.le, (div_le_iff₀ hd).2 ?_⟩
  linarith only [(h i).2]

@[simp] theorem eval_coord (z : ℕ → ℝ) (i : ℕ) : (coord i).eval (unitCoordinates z) = z i := by
  have hd : (high i : ℝ) - (low i : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt (low_lt_high i)))
  simp only [coord, eval_plus, eval_times, eval_k, eval_v, Rat.cast_sub, unitCoordinates]
  field_simp
  ring

def point : ℕ → Expr × Expr
  | 0 => (0, coord 0)
  | 1 => (coord 1, 0)
  | 2 => (coord 2, 0)
  | 3 => (1, coord 3)
  | 4 => (1, coord 4)
  | 5 => (coord 5, 1)
  | 6 => (coord 6, coord 8)
  | 7 => (0, coord 7)
  | 8 => (coord 9, coord 10)
  | _ => (0,0)

def tri (i j l : ℕ) : Expr := esarea (point i) (point j) (point l)

def signed (positive : Bool) (e : Expr) : Expr := if positive then e else 0 - e

def triangleFactor (positive : Bool) (i j l : ℕ) : Expr :=
  signed positive (tri i j l) - k σ

def affineFactor (i : ℕ) : Expr :=
  if i < 22 then
    if i % 2 = 0 then coord (i/2) - k (low (i/2)) else k (high (i/2)) - coord (i/2)
  else
    match i with
    | 22 => coord 7 - coord 0 - k σ
    | 23 => k (697 / 790) - coord 7 + coord 0
    | 24 => coord 4 - coord 3 - k σ
    | 25 => k (697 / 790) - coord 4 + coord 3
    | 26 => coord 2 - coord 1 - k (117 / 1000)
    | 27 => k (79 / 100) - coord 2 + coord 1
    | 28 => coord 5 - coord 1
    | 29 => coord 2 - coord 5
    | 30 => coord 5 - coord 6
    | 31 => coord 7 - coord 3
    | 32 => coord 4 - coord 0
    | 33 => coord 8 - coord 7 - k (3 * σ)
    | 34 => coord 10 - coord 7 - k σ
    | 35 => coord 4 - coord 7
    | _ => 0

def capFactor : Expr := tri 5 6 7 - k (3 * σ)

def endpointFactor : Expr := coord 5 * (1 - coord 0) - k (K * σ)

def leftEarFactor : Expr := coord 7 * coord 2 - k (4 * σ)

def rightEarFactor : Expr := coord 4 * (1 - coord 1) - k (4 * σ)

def supportFactor : Expr :=
  coord 5 * coord 5 * (coord 8 - coord 0) - coord 5 * coord 6 * (1 - coord 0) -
    k (K * σ) * (coord 5 - coord 6)

end Heilbronn.Ten.SevenBoundary.SameUpperCap
