module

public import Heilbronn.Ten.Certificate

/-!
# Factors of the printed eight-contact polynomial rows

The coordinate order is `a,b,c,d,e,f,g,h,x,y,u,v`. The manuscript
bounds the twelve coordinates in one closed rational box. Substitute an
affine image of the unit cube into each named factor, as in the common
nine-point certificate checker.
-/

@[expose] public section

namespace Heilbronn.Ten.EightBoundary.Tables

open Cert Cert.Expr

/-- The three displacement-factor catalogues in the four manuscripts. -/
inductive Domain
  | threeFive
  | sameSide
  | cornerEdge
  deriving DecidableEq

def ell : ℚ := 31 / 251

def cap : ℚ := 31657 / 55000

def threshold : ℚ := 93 / 1000

def low (i : ℕ) : ℚ :=
  if i ∈ [2, 4, 5, 7] then 1 - cap else ell

def high (i : ℕ) : ℚ :=
  if i ∈ [0, 1, 3, 6] then cap else 1 - ell

theorem low_lt_high (i : ℕ) : low i < high i := by
  unfold low high ell cap
  split <;> split <;> norm_num

/-- The coordinate of the original box, from a coordinate of the unit cube. -/
def coord (i : ℕ) : Expr := k (low i) + k (high i - low i) * v i

noncomputable def unitCoordinates (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  (x i - low i) / (high i - low i)

theorem unitCoordinates_mem {x : ℕ → ℝ}
    (h : ∀ i, (low i : ℝ) ≤ x i ∧ x i ≤ (high i : ℝ)) (i : ℕ) :
    0 ≤ unitCoordinates x i ∧ unitCoordinates x i ≤ 1 := by
  have hd : (0 : ℝ) < (high i : ℝ) - (low i : ℝ) :=
    sub_pos.mpr (by exact_mod_cast low_lt_high i)
  refine ⟨div_nonneg (sub_nonneg.mpr (h i).1) hd.le, (div_le_iff₀ hd).2 ?_⟩
  linarith only [(h i).2]

@[simp]
theorem eval_coord (x : ℕ → ℝ) (i : ℕ) : (coord i).eval (unitCoordinates x) = x i := by
  have hd : (high i : ℝ) - (low i : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt (low_lt_high i)))
  simp only [coord, eval_plus, eval_times, eval_k, eval_v, Rat.cast_sub, unitCoordinates]
  field_simp
  ring

/-- The ten labeled points, in order `A B C D E F G H O P`. -/
def point : ℕ → Expr × Expr
  | 0 => (0, coord 0)
  | 1 => (coord 1, 0)
  | 2 => (coord 2, 0)
  | 3 => (1, coord 3)
  | 4 => (1, coord 4)
  | 5 => (coord 5, 1)
  | 6 => (coord 6, 1)
  | 7 => (0, coord 7)
  | 8 => (coord 8, coord 9)
  | 9 => (coord 10, coord 11)
  | _ => (0, 0)

def tri (i j l : ℕ) : Expr := esarea (point i) (point j) (point l)

/-- Doubled polygon area via the fan at the first vertex. -/
def hull : List ℕ → Expr
  | [i, j, l] => tri i j l
  | [i, j, l, m] => tri i j l + tri i l m
  | _ => 0

def signed (positive : Bool) (e : Expr) : Expr := if positive then e else 0 - e

def displacementX : Expr := coord 10 - coord 8

def displacementY : Expr := coord 11 - coord 9

def span (i : ℕ) : Expr :=
  match i with
  | 0 => coord 7 - coord 0
  | 1 => coord 2 - coord 1
  | 2 => coord 4 - coord 3
  | _ => coord 5 - coord 6

/-- The factors called `L0`, ..., `L39` in the manuscripts. -/
def affineFactor (domain : Domain) (i : ℕ) : Expr :=
  if i < 24 then
    if i % 2 = 0 then coord (i / 2) - k (low (i / 2))
    else k (high (i / 2)) - coord (i / 2)
  else if i < 32 then
    if i % 2 = 0 then span ((i - 24) / 2) - k (5115 / 31657)
    else k (753 / 1000) - span ((i - 24) / 2)
  else
    match i with
    | 32 => coord 4 - coord 0 - k (21 / 250)
    | 33 => coord 7 - coord 3 - k (21 / 250)
    | 34 => coord 5 - coord 1 - k (21 / 250)
    | 35 => coord 2 - coord 6 - k (21 / 250)
    | 36 =>
        displacementX - k (if domain = .cornerEdge then 2 * threshold else 62 / 251)
    | 37 =>
        match domain with
        | .threeFive => span 0 - k (3 * threshold)
        | .sameSide => k (1 - 2 * ell) - displacementX
        | .cornerEdge => displacementY - k (2 * threshold)
    | 38 => k (1 - 2 * ell) * displacementX - displacementY - k (2 * threshold)
    | 39 => k (1 - 2 * ell) * displacementX + displacementY - k (2 * threshold)
    | _ => 0

def triangleFactor (positive : Bool) (i j l : ℕ) : Expr :=
  signed positive (tri i j l) - k threshold

def capFactor (i j l : ℕ) : Expr :=
  k (69 / 100) - tri i j l

def occupancyFactor (vertices : List ℕ) (n : ℕ) : Expr :=
  let multiplier : ℚ :=
    if vertices.length = 3 then
      if n = 1 then 3 else 149 / 20
    else
      if n = 1 then 24 / 5 else 8
  hull vertices - k (multiplier * threshold)

/-- The diagonal spread factor. Its sign is fixed by the opposite OP signs
at the two ends of the diagonal. -/
def spreadFactor (vertices : List ℕ) (i j : ℕ) (positive : Bool) (multiplier : ℚ) : Expr :=
  hull vertices - k (multiplier * threshold) -
    signed positive (tri j 8 9 - tri i 8 9)

export TableCertificate (scaledWeights row_false)

end Heilbronn.Ten.EightBoundary.Tables
