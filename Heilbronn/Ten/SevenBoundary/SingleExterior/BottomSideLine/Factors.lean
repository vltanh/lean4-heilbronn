module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcFactors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive.Factors

/-! The common rational coordinate box for the BC/FG line class. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.BottomSideLine

open Cert Cert.Expr
open SignTrace

abbrev σ : ℚ := Metric.σ
abbrev eta : ℚ := Metric.eta
abbrev ell : ℚ := Metric.ell

def low : ℕ → ℚ
  | 10 => 3*eta
  | i => TopThreeFive.low false i

def high : ℕ → ℚ
  | 6 => 3/5
  | 12 => 1-σ-2*eta
  | i => TopThreeFive.high false i

theorem low_lt_high (i : ℕ) : low i < high i := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    norm_num [low,high,σ,eta,ell,TopThreeFive.low,TopThreeFive.high,TopThreeFive.lowX,TopThreeFive.highH,Metric.low,Metric.high,Metric.eta,Metric.ell,
      Metric.σ,Metric.hMin,Metric.hMax,Metric.xMin,Metric.fMin,Metric.gMax]

def Box (z : ℕ → ℝ) : Prop :=
  ∀ i, (low i : ℝ) ≤ z i ∧ z i ≤ (high i : ℝ)

def coord (i : ℕ) : Expr := k (low i)+k (high i-low i)*v i

noncomputable def unitCoordinates (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  (z i-(low i : ℝ))/((high i : ℝ)-(low i : ℝ))

theorem unit_mem {z : ℕ → ℝ} (hz : Box z) (i : ℕ) :
    0 ≤ unitCoordinates z i ∧ unitCoordinates z i ≤ 1 := by
  have hd : (0 : ℝ) < (high i : ℝ)-(low i : ℝ) :=
    sub_pos.mpr (by exact_mod_cast low_lt_high i)
  exact ⟨div_nonneg (sub_nonneg.mpr (hz i).1) hd.le,
    (div_le_iff₀ hd).2 (by linarith only [(hz i).2])⟩

@[simp] theorem eval_coord (z : ℕ → ℝ) (i : ℕ) :
    (coord i).eval (unitCoordinates z) = z i := by
  have hd : (high i : ℝ)-(low i : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt (low_lt_high i)))
  simp only [coord,eval_plus,eval_times,eval_k,eval_v,Rat.cast_sub,unitCoordinates]
  field_simp
  ring

def affine (i : ℕ) : Expr :=
  let C := coord
  if i < 26 then
    if i % 2 = 0 then C (i/2)-k (low (i/2)) else k (high (i/2))-C (i/2)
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
    | 37 => C 8-C 7-k σ
    | 38 => C 10-C 12-k (2*eta)
    | _ => 0

end Heilbronn.Ten.SevenBoundary.SingleExterior.BottomSideLine
