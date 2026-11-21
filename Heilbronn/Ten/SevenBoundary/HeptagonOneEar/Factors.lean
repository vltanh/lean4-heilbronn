module

public import Heilbronn.Ten.Certificate
public import Heilbronn.Ten.SignTrace

/-! The 13 coordinates and factors of `N7_HEPTAGON_ONE_EAR.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.HeptagonOneEar

open Cert Cert.Expr

def σ : ℚ := 93/1000
def eta : ℚ := 93/790
def ell : ℚ := 7347/69700
def maxX : ℚ := 1-ell
def minHeight : ℚ := 4*σ/maxX
def K : ℚ := 149/20

def low : ℕ → ℚ
  | 0 | 3 | 8 | 10 | 12 => eta
  | 1 | 2 | 5 | 6 | 9 | 11 => ell
  | 4 | 7 => minHeight
  | _ => 0

def high : ℕ → ℚ
  | 0 | 4 | 8 | 10 | 12 => 1-σ
  | 1 => 1-4*σ/(1-σ)
  | 2 | 5 | 6 | 9 | 11 => maxX
  | 3 => 1-2*σ
  | _ => 1

theorem low_lt_high (i : ℕ) : low i < high i := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    norm_num [low, high, σ, eta, ell, maxX, minHeight]

def coord (i : ℕ) : Expr := k (low i) + k (high i-low i) * v i

noncomputable def unitCoordinates (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  (z i-(low i : ℝ))/((high i : ℝ)-(low i : ℝ))

theorem unitCoordinates_mem {z : ℕ → ℝ} (h : ∀ i, (low i : ℝ) ≤ z i ∧ z i ≤ (high i : ℝ))
    (i : ℕ) : 0 ≤ unitCoordinates z i ∧ unitCoordinates z i ≤ 1 := by
  have hd : (0 : ℝ) < (high i : ℝ)-(low i : ℝ) :=
    sub_pos.mpr (by exact_mod_cast low_lt_high i)
  refine ⟨div_nonneg (sub_nonneg.mpr (h i).1) hd.le, (div_le_iff₀ hd).2 ?_⟩
  linarith only [(h i).2]

@[simp] theorem eval_coord (z : ℕ → ℝ) (i : ℕ) : (coord i).eval (unitCoordinates z) = z i := by
  have hd : (high i : ℝ)-(low i : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt (low_lt_high i)))
  simp only [coord, eval_plus, eval_times, eval_k, eval_v, Rat.cast_sub, unitCoordinates]
  field_simp
  ring

/-- Labels are ordered as the seven actual hull vertices, then the lower, upper and ear points. -/
def point : ℕ → Expr × Expr
  | 0 => (0,coord 0)
  | 1 => (coord 1,0)
  | 2 => (coord 2,0)
  | 3 => (1,coord 3)
  | 4 => (1,coord 4)
  | 5 => (coord 5,1)
  | 6 => (0,coord 7)
  | 7 => (coord 6,coord 8)
  | 8 => (coord 9,coord 10)
  | 9 => (coord 11,coord 12)
  | _ => (0,0)

def tri (t : SignTrace.Bracket) : Expr := esarea (point t.1) (point t.2.1) (point t.2.2)

def affineFactor (i : ℕ) : Expr :=
  if i < 26 then
    if i % 2 = 0 then coord (i/2) - k (low (i/2)) else k (high (i/2)) - coord (i/2)
  else match i with
  | 26 => coord 7 - coord 0 - k σ
  | 27 => k (697/790) - coord 7 + coord 0
  | 28 => coord 4 - coord 3 - k σ
  | 29 => k (697/790) - coord 4 + coord 3
  | 30 => coord 2 - coord 1 - k (117/1000)
  | 31 => k (79/100) - coord 2 + coord 1
  | 32 => coord 5 - coord 1
  | 33 => coord 2 - coord 5
  | 34 => coord 7 - coord 4
  | 35 => coord 4 - coord 0
  | _ => 0

inductive Factor
  | affine (i : ℕ)
  | triangle (t : SignTrace.Bracket) (positive : Bool)
  | earLower | earRight | earArea
  | quad (fourth : ℕ)
  | extra

def Factor.expr : Factor → Expr
  | .affine i => affineFactor i
  | .triangle t sg => (if sg then tri t else 0 - tri t) - k σ
  | .earLower => coord 7 * coord 2 - k ((29/5)*σ)
  | .earRight => coord 4 * (1-coord 1) - k (K*σ)
  | .earArea => tri (2,3,4) - k (3*σ)
  | .quad j => tri (2,3,4) + tri (2,4,j) - k ((24/5)*σ)
  | .extra => tri (2,3,4) + k (11*σ) * (coord 3 + (coord 7-coord 4)*(1-coord 2))

end Heilbronn.Ten.SevenBoundary.HeptagonOneEar
