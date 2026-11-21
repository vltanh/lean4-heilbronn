module

public import Heilbronn.Ten.Certificate

/-! The five short-arc sums in `N7_OP_LINE_CAPS.md`, in the printed coordinate order. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.Metric

open Cert Cert.Expr

def σ : ℚ := 93/1000
def eta : ℚ := 93/790
def ell : ℚ := 7347/69700
def hMin : ℚ := 4*σ/(1-ell)
def hMax : ℚ := 1-σ
def fMin : ℚ := 4*σ/(1-eta)
def xMin : ℚ := σ/(hMax-eta)
def gMax : ℚ := 1-ell-σ/(1-hMin)

def low : ℕ → ℚ
  | 0 | 3 => eta
  | 1 | 6 => xMin
  | 2 => ell
  | 4 | 7 => hMin
  | 5 => fMin
  | 8 => hMin+σ
  | _ => 0

def high : ℕ → ℚ
  | 0 => 1-4*σ
  | 1 | 2 | 5 => 1-ell
  | 3 | 7 => hMax
  | 6 => gMax
  | _ => 1

theorem low_lt_high (i : ℕ) : low i < high i := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    norm_num [low,high,σ,eta,ell,hMin,hMax,fMin,xMin,gMax]

def Box (z : ℕ → ℝ) : Prop := ∀ i, (low i : ℝ) ≤ z i ∧ z i ≤ (high i : ℝ)

def coord (i : ℕ) : Expr := k (low i) + k (high i-low i)*v i

noncomputable def unitCoordinates (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  (z i-(low i : ℝ))/((high i : ℝ)-(low i : ℝ))

theorem unit_mem {z : ℕ → ℝ} (hz : Box z) (i : ℕ) :
    0 ≤ unitCoordinates z i ∧ unitCoordinates z i ≤ 1 := by
  have hd : (0 : ℝ) < (high i : ℝ)-(low i : ℝ) := sub_pos.mpr (by exact_mod_cast low_lt_high i)
  exact ⟨div_nonneg (sub_nonneg.mpr (hz i).1) hd.le,
    (div_le_iff₀ hd).2 (by linarith only [(hz i).2])⟩

@[simp] theorem eval_coord (z : ℕ → ℝ) (i : ℕ) : (coord i).eval (unitCoordinates z) = z i := by
  have hd : (high i : ℝ)-(low i : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt (low_lt_high i)))
  simp only [coord,eval_plus,eval_times,eval_k,eval_v,Rat.cast_sub,unitCoordinates]
  field_simp
  ring

def point : ℕ → Expr × Expr
  | 0 => (0,coord 0)
  | 1 => (coord 1,0)
  | 2 => (coord 2,0)
  | 3 => (1,coord 3)
  | 4 => (1,coord 4)
  | 5 => (coord 5,1)
  | 6 => (coord 6,coord 8)
  | 7 => (0,coord 7)
  | _ => (0,0)

def tri (i j k : ℕ) : Expr := esarea (point i) (point j) (point k)

def affineExpr (i : ℕ) : Expr :=
  if i < 18 then
    if i % 2 = 0 then coord (i/2)-k (low (i/2)) else k (high (i/2))-coord (i/2)
  else match i with
    | 18 => coord 7-coord 0-k σ
    | 19 => k (697/790)-coord 7+coord 0
    | 20 => coord 4-coord 3-k σ
    | 21 => k (697/790)-coord 4+coord 3
    | 22 => coord 2-coord 1-k (117/1000)
    | 23 => k (79/100)-coord 2+coord 1
    | 24 => coord 5-coord 1
    | 25 => coord 2-coord 5
    | 26 => coord 5-coord 6
    | 27 => coord 7-coord 3
    | 28 => coord 4-coord 0
    | 29 => coord 8-coord 7-k σ
    | 30 => coord 4-coord 7
    | _ => 0

inductive Row
  | BR | TR | ABCD | CDEF | GHAB
  deriving DecidableEq

inductive Factor
  | affine (i : Fin 31)
  | triangle (i j k : Fin 8)
  | EP | EL | ER | SUP
  | AHGFE | BCDEF | DEFGH | HABCD | ABCDE
  | bad (row : Row)
  deriving DecidableEq

def Factor.expr : Factor → Expr
  | .affine i => affineExpr i.val
  | .triangle i j l => tri i.val j.val l.val-k σ
  | .EP => coord 5*(1-coord 0)-k (4*σ)
  | .EL => coord 7*coord 2-k (4*σ)
  | .ER => coord 4*(1-coord 1)-k (4*σ)
  | .SUP => coord 5*coord 5*(coord 8-coord 0)-
      coord 5*coord 6*(1-coord 0)-k (4*σ)*(coord 5-coord 6)
  | .AHGFE => coord 5*(1-coord 4)+(1-coord 5)*(1-coord 0-k (11*σ))
  | .BCDEF => coord 4*(1-coord 5)+(1-coord 4)*(1-coord 1-k (11*σ))
  | .DEFGH => coord 6*(coord 7-coord 3)+coord 8-coord 7-k (11*σ)*coord 6
  | .HABCD => (coord 7-k (11*σ))*(1-coord 2)+coord 3*coord 2
  | .ABCDE => (coord 4-k (11*σ))*coord 1+coord 0*(1-coord 1)
  | .bad .BR => coord 4*(1-coord 1)-k (9*σ)
  | .bad .TR => (1-coord 6)*((1-coord 3)*(coord 5-coord 6)+(1-coord 8)*(1-coord 5))-
      k (9*σ)*(coord 5-coord 6)
  | .bad .ABCD => tri 0 1 2+tri 0 2 3-k (8*σ)
  | .bad .CDEF => tri 2 3 4+tri 2 4 5-k (8*σ)
  | .bad .GHAB => tri 6 7 0+tri 6 0 1-k (8*σ)

end Heilbronn.Ten.SevenBoundary.SingleExterior.Metric
