module

public import Heilbronn.Ten.Certificate

/-! The normalized diagonal coordinates and factors of `QUADRILATERAL_THREE.md`. -/

@[expose] public section

namespace Heilbronn.Ten.QuadrilateralThree

open Cert Cert.Expr

/-- The four sector patterns for the three points. -/
inductive Pattern
  | same
  | adjacent
  | opposite
  | three
  deriving DecidableEq

def σ : ℚ := 93 / 1000

def K : ℚ := 149 / 20

def J : ℚ := 4427 / 500

/-- The normalized doubled clearances for the affine and square arguments. -/
inductive Threshold
  | affine | square
  deriving DecidableEq

def Threshold.rat : Threshold → ℚ
  | .affine => σ
  | .square => 91 / 1000

noncomputable def Threshold.real : Threshold → ℝ
  | .affine => 93 / 1000
  | .square => 91 / 1000

noncomputable def Threshold.half : Threshold → ℝ
  | .affine => 93 / 2000
  | .square => 91 / 2000

@[simp] theorem Threshold.cast_rat (t : Threshold) : (t.rat : ℝ) = t.real := by
  cases t <;> norm_num [Threshold.rat, Threshold.real, σ]

theorem Threshold.half_eq (t : Threshold) : t.half = t.real / 2 := by
  cases t <;> norm_num [Threshold.half, Threshold.real]

theorem Threshold.real_pos (t : Threshold) : 0 < t.real := by
  cases t <;> norm_num [Threshold.real]

theorem Threshold.half_pos (t : Threshold) : 0 < t.half := by
  rw [t.half_eq]
  exact div_pos t.real_pos (by norm_num)

theorem Threshold.inv_eleven_lt (t : Threshold) : 1 / 11 < t.real := by
  cases t <;> norm_num [Threshold.real]

/-- The lower bounds on `a,b,x,y,u,v,r,w`. -/
def low (p : Pattern) (i : ℕ) (t : Threshold := .affine) : ℚ :=
  match i with
  | 0 => match p with
    | .same => t.rat
    | .adjacent | .opposite => 3 * t.rat
    | .three => K * t.rat
  | 1 => if p = .same ∨ p = .adjacent then t.rat else 3 * t.rat
  | _ => t.rat

/-- The upper bounds on `a,b,x,y,u,v,r,w`. -/
def high (p : Pattern) (i : ℕ) (t : Threshold := .affine) : ℚ :=
  match i with
  | 0 => match p with
    | .same => 1 - J * t.rat
    | .adjacent | .opposite => 1 - K * t.rat
    | .three => 1 - 3 * t.rat
  | 1 => if p = .same ∨ p = .adjacent then 1 - J * t.rat else 1 - K * t.rat
  | _ => 1 - 2 * t.rat

theorem low_lt_high (p : Pattern) (i : ℕ) (t : Threshold := .affine) :
    low p i t < high p i t := by
  rcases i with _ | _ | i <;> cases p <;> cases t <;>
    norm_num [low, high, Threshold.rat, σ, K, J]

/-- Place each coordinate in its interval by an affine map of the unit cube. -/
def coord (p : Pattern) (i : ℕ) (t : Threshold := .affine) : Expr :=
  k (low p i t) + k (high p i t - low p i t) * v i

noncomputable def unitCoordinates (p : Pattern) (x : ℕ → ℝ)
    (t : Threshold := .affine) : ℕ → ℝ := fun i =>
  (x i - (low p i t : ℝ)) / ((high p i t : ℝ) - (low p i t : ℝ))

theorem unitCoordinates_mem {p : Pattern} {x : ℕ → ℝ} {t : Threshold}
    (h : ∀ i, (low p i t : ℝ) ≤ x i ∧ x i ≤ (high p i t : ℝ)) (i : ℕ) :
    0 ≤ unitCoordinates p x t i ∧ unitCoordinates p x t i ≤ 1 := by
  have hd : (0 : ℝ) < (high p i t : ℝ) - (low p i t : ℝ) :=
    sub_pos.mpr (by exact_mod_cast low_lt_high p i t)
  refine ⟨div_nonneg (sub_nonneg.mpr (h i).1) hd.le, (div_le_iff₀ hd).2 ?_⟩
  linarith only [(h i).2]

@[simp] theorem eval_coord (p : Pattern) (x : ℕ → ℝ) (i : ℕ) (t : Threshold := .affine) :
    (coord p i t).eval (unitCoordinates p x t) = x i := by
  have hd : (high p i t : ℝ) - (low p i t : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt (low_lt_high p i t)))
  simp only [coord, eval_plus, eval_times, eval_k, eval_v, Rat.cast_sub, unitCoordinates]
  field_simp
  ring

/-- Negative signs on the coordinates of the free points by sector pattern. -/
def negative (p : Pattern) (i : ℕ) : Bool :=
  match p with
  | .same => false
  | .adjacent => i == 6
  | .opposite => i == 6 || i == 7
  | .three => i == 4 || i == 6 || i == 7

def signed (positive : Bool) (e : Expr) : Expr := if positive then e else 0 - e

def point (p : Pattern) (i : ℕ) (t : Threshold := .affine) : Expr × Expr :=
  match i with
  | 0 => (0 - coord p 0 t, 0)
  | 1 => (0, 0 - coord p 1 t)
  | 2 => (1 - coord p 0 t, 0)
  | 3 => (0, 1 - coord p 1 t)
  | 4 => (coord p 2 t, coord p 3 t)
  | 5 => (signed (!negative p 4) (coord p 4 t), coord p 5 t)
  | 6 => (signed (!negative p 6) (coord p 6 t), signed (!negative p 7) (coord p 7 t))
  | _ => (0, 0)

def tri (p : Pattern) (i j k : ℕ) (t : Threshold := .affine) : Expr :=
  esarea (point p i t) (point p j t) (point p k t)

def affineFactor (p : Pattern) (i : ℕ) (t : Threshold := .affine) : Expr :=
  if i < 16 then
    if i % 2 = 0 then coord p (i / 2) t - k (low p (i / 2) t)
    else k (high p (i / 2) t) - coord p (i / 2) t
  else
    match i with
    | 16 => k (1 - 6 * t.rat) - coord p 2 t - coord p 6 t
    | 17 => k (1 - 6 * t.rat) - coord p 3 t - coord p 7 t
    | 18 => k (1 - 6 * t.rat) - coord p 4 t - coord p 6 t
    | 19 => k (1 - 6 * t.rat) - coord p 5 t - coord p 7 t
    | _ => 0

def triangleFactor (p : Pattern) (positive : Bool) (i j l : ℕ) (t : Threshold := .affine) : Expr :=
  signed positive (tri p i j l t) - k t.rat

def occupancyFactor (p : Pattern) (vertices : List ℕ) (positive : Bool) (n : ℕ)
    (t : Threshold := .affine) : Expr :=
  match vertices with
  | [a, b, c] =>
    signed positive (tri p a b c t) - k ((if n = 1 then 3 else if n = 2 then K else J) * t.rat)
  | [a, b, c, d] =>
    tri p a b c t + tri p a c d t - k ((if n = 1 then 24 / 5 else 8) * t.rat)
  | _ => 0

end Heilbronn.Ten.QuadrilateralThree
