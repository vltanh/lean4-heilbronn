module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive.Factors

/-! The rational boxes and fixed factors of the projected sign chamber. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ProjectedSigns

open SignTrace Cert Cert.Expr
open Heilbronn.Ten.SevenBoundary.SingleExterior.Metric (σ eta ell)

def E₀ : ℚ := 31/251
def C₀ : ℚ := 31657/55000

@[simp] def lowGE : ℕ → ℚ
  | 0 | 1 | 3 | 6 | 9 | 10 | 11 | 12 => E₀
  | 2 | 4 | 5 | 7 => 1-C₀
  | 8 => eta
  | _ => 0

@[simp] def lowLE : ℕ → ℚ
  | 0 | 3 | 4 | 7 | 8 | 10 | 12 => eta
  | 1 | 2 | 5 | 6 | 9 | 11 => ell
  | _ => 0

@[simp] def highGE : ℕ → ℚ
  | 0 | 1 | 3 | 6 => C₀
  | 2 | 4 | 5 | 7 | 9 | 10 | 11 | 12 => 1-E₀
  | _ => 1

@[simp] def highLE : ℕ → ℚ
  | 1 | 2 | 5 | 6 | 9 | 11 => 1-ell
  | _ => 1

def low (ge : Bool) (i : ℕ) : ℚ := if ge then lowGE i else lowLE i

def high (ge : Bool) (i : ℕ) : ℚ := if ge then highGE i else highLE i

theorem low_lt_high (ge : Bool) (i : ℕ) : low ge i < high ge i := by
  cases ge <;>
    (rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i) <;>
    norm_num [low,high,E₀,C₀,Metric.eta,Metric.ell]

def Box (ge : Bool) (z : ℕ → ℝ) : Prop := ∀ i, (low ge i : ℝ) ≤ z i ∧ z i ≤ (high ge i : ℝ)

def coord (ge : Bool) (i : ℕ) : Expr := k (low ge i)+k (high ge i-low ge i)*v i

noncomputable def unitCoordinates (ge : Bool) (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  (z i-(low ge i : ℝ))/((high ge i : ℝ)-(low ge i : ℝ))

theorem unit_mem {ge : Bool} {z : ℕ → ℝ} (hz : Box ge z) (i : ℕ) :
    0 ≤ unitCoordinates ge z i ∧ unitCoordinates ge z i ≤ 1 := by
  have hd : (0:ℝ) < (high ge i : ℝ)-(low ge i : ℝ) :=
    sub_pos.mpr (by exact_mod_cast low_lt_high ge i)
  exact ⟨div_nonneg (sub_nonneg.mpr (hz i).1) hd.le,
    (div_le_iff₀ hd).2 (by linarith only [(hz i).2])⟩

@[simp] theorem eval_coord (ge : Bool) (z : ℕ → ℝ) (i : ℕ) :
    (coord ge i).eval (unitCoordinates ge z) = z i := by
  have hd : (high ge i : ℝ)-(low ge i : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt (low_lt_high ge i)))
  simp only [coord,eval_plus,eval_times,eval_k,eval_v,Rat.cast_sub,unitCoordinates]
  field_simp
  ring

def point (ge : Bool) : ℕ → Expr × Expr
  | 0 => (0,coord ge 0)
  | 1 => (coord ge 1,0)
  | 2 => (coord ge 2,0)
  | 3 => (1,coord ge 3)
  | 4 => (1,coord ge 4)
  | 5 => (coord ge 5,1)
  | 6 => (coord ge 6,coord ge 8)
  | 7 => (0,coord ge 7)
  | 8 => (coord ge 9,coord ge 10)
  | 9 => (coord ge 11,coord ge 12)
  | _ => (0,0)

def tri (ge : Bool) (t : Bracket) : Expr := esarea (point ge t.1) (point ge t.2.1) (point ge t.2.2)

def affine (ge : Bool) (i : ℕ) : Expr :=
  let C := coord ge
  if i < 26 then
    if i % 2 = 0 then C (i/2)-k (low ge (i/2)) else k (high ge (i/2))-C (i/2)
  else match i with
    | 26 => C 7-C 0-k σ
    | 27 => k (697/790)-C 7+C 0
    | 28 => C 4-C 3-k σ
    | 29 => k (697/790)-C 4+C 3
    | 30 => C 2-C 1-k (117/1000)
    | 31 => k (79/100)-C 2+C 1
    | 32 => C 5-C 1
    | 33 => C 2-C 5
    | 34 => C 5-C 6
    | 35 => C 7-C 3
    | 36 => C 4-C 0
    | 37 => C 11-C 9-k (2*σ)
    | 38 => C 12-C 10-k (2*σ)
    | 39 => C 1-C 9
    | 40 => C 8-C 7-k σ
    | 41 => if ge then C 7-C 4 else C 4-C 7
    | 42 => C 4-C 0-k (21/250)
    | 43 => C 7-C 3-k (21/250)
    | 44 => C 5-C 1-k (21/250)
    | 45 => C 2-C 6-k (21/250)
    | 46 => k (753/1000)-C 7+C 0
    | 47 => k (753/1000)-C 4+C 3
    | 48 => k (753/1000)-C 2+C 1
    | 49 => k (753/1000)-C 5+C 6
    | _ => 0

inductive Factor
  | affine (i : Fin 50)
  | triangle (t : Bracket) (sg : Bool)
  | spreadAE

def Factor.expr (ge : Bool) : Factor → Expr :=
  let C := coord ge
  fun v => match v with
  | .affine i => ProjectedSigns.affine ge i.val
  | .triangle t sg => TopThreeFive.signed sg (tri ge t)-k σ
  | .spreadAE => 1-(C 4-C 0)*(C 5-C 1)-k (6*σ)-(C 12-C 10-(C 4-C 0)*(C 11-C 9))

end Heilbronn.Ten.SevenBoundary.SingleExterior.ProjectedSigns
