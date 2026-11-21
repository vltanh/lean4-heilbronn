module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcFactors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive.Factors

/-! The two rational coordinate boxes for the AH/DE line class. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.VerticalSideLine

open Cert Cert.Expr
open SignTrace

abbrev σ : ℚ := Metric.σ
abbrev eta : ℚ := Metric.eta
abbrev ell : ℚ := Metric.ell

def low (tight : Bool) : ℕ → ℚ
  | 11 => 3*TopThreeFive.lowX tight
  | i => TopThreeFive.low tight i

def high (tight : Bool) : ℕ → ℚ
  | 6 => 3/5
  | 9 => 1-ell-2*TopThreeFive.lowX tight
  | i => TopThreeFive.high tight i

theorem low_lt_high (tight : Bool) (i : ℕ) : low tight i < high tight i := by
  cases tight <;>
    (rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i) <;>
    norm_num [low,high,σ,eta,ell,TopThreeFive.low,TopThreeFive.high,TopThreeFive.K,
      TopThreeFive.lowX,TopThreeFive.highH,TopThreeFive.lowH,TopThreeFive.lowE,TopThreeFive.lowF,
      Metric.low,Metric.high,Metric.eta,Metric.ell,Metric.σ,Metric.hMin,Metric.hMax,Metric.xMin,
      Metric.fMin,Metric.gMax]

def Box (tight : Bool) (z : ℕ → ℝ) : Prop :=
  ∀ i, (low tight i : ℝ) ≤ z i ∧ z i ≤ (high tight i : ℝ)

def coord (tight : Bool) (i : ℕ) : Expr := k (low tight i)+k (high tight i-low tight i)*v i

noncomputable def unitCoordinates (tight : Bool) (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  (z i-(low tight i : ℝ))/((high tight i : ℝ)-(low tight i : ℝ))

theorem unit_mem {tight : Bool} {z : ℕ → ℝ} (hz : Box tight z) (i : ℕ) :
    0 ≤ unitCoordinates tight z i ∧ unitCoordinates tight z i ≤ 1 := by
  have hd : (0 : ℝ) < (high tight i : ℝ)-(low tight i : ℝ) :=
    sub_pos.mpr (by exact_mod_cast low_lt_high tight i)
  exact ⟨div_nonneg (sub_nonneg.mpr (hz i).1) hd.le,
    (div_le_iff₀ hd).2 (by linarith only [(hz i).2])⟩

@[simp] theorem eval_coord (tight : Bool) (z : ℕ → ℝ) (i : ℕ) :
    (coord tight i).eval (unitCoordinates tight z) = z i := by
  have hd : (high tight i : ℝ)-(low tight i : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt (low_lt_high tight i)))
  simp only [coord,eval_plus,eval_times,eval_k,eval_v,Rat.cast_sub,unitCoordinates]
  field_simp
  ring

def affine (tight : Bool) (i : ℕ) : Expr :=
  let C := coord tight
  if i < 26 then
    if i % 2 = 0 then C (i/2)-k (low tight (i/2)) else k (high tight (i/2))-C (i/2)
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
    | 38 => C 11-C 9-k (2*TopThreeFive.lowX tight)
    | 39 => C 11-C 9-k (2*ell)
    | 40 => if tight then C 6-C 9-k (2*TopThreeFive.lowX tight)
      else k (1-eta)*(C 11-C 9)+C 10-C 12-k (2*σ)
    | 41 => if tight then k (1-eta)*(C 11-C 9)+C 10-C 12-k (2*σ)
      else k (TopThreeFive.highH false-eta)*(C 11-C 9)+C 12-C 10-k (2*σ)
    | 42 => k (TopThreeFive.highH true-eta)*(C 11-C 9)+C 12-C 10-k (2*σ)
    | _ => 0

end Heilbronn.Ten.SevenBoundary.SingleExterior.VerticalSideLine
