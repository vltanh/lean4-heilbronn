module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.Metric.Factors
public import Heilbronn.Ten.SignTrace.Interpolation

/-! Polynomial factors for the eleven rows of the top three-vertex arc. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive

open Cert Cert.Expr
open SignTrace

abbrev σ : ℚ := Metric.σ
abbrev eta : ℚ := Metric.eta
abbrev ell : ℚ := Metric.ell

def K : ℚ := 149/20
def highH (extra : Bool) : ℚ := if extra then 203/250 else Metric.hMax
def lowH (extra : Bool) : ℚ := if extra then 257/500 else Metric.hMin
def lowX (extra : Bool) : ℚ := σ/(highH extra-eta)
def lowF : ℚ := K*σ/(1-eta)
def lowE : ℚ := eta+σ/(1-lowF)

def low (extra : Bool) : ℕ → ℚ
  | 9 | 11 => lowX extra
  | 10 | 12 => eta
  | i =>
    if extra then
      match i with
      | 0 | 3 => eta
      | 1 => lowX true
      | 2 | 5 => lowF
      | 4 => lowE
      | 6 => 3*lowX true
      | 7 => lowH true
      | 8 => lowH true+σ
      | _ => 0
    else Metric.low i

def high (extra : Bool) : ℕ → ℚ
  | 9 | 11 => 1-ell
  | 10 | 12 => 1-σ
  | i =>
    if extra then
      match i with
      | 0 => 1-K*σ
      | 3 | 7 => highH true
      | 6 => 1-ell-σ/(1-lowH true)
      | _ => Metric.high i
    else Metric.high i

theorem low_lt_high (extra : Bool) (i : ℕ) : low extra i < high extra i := by
  cases extra <;>
    (rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i) <;>
    norm_num [low,high,σ,eta,ell,K,lowF,lowE,lowX,lowH,highH,Metric.low,Metric.high,
      Metric.eta,Metric.ell,Metric.σ,Metric.hMin,Metric.hMax,Metric.xMin,Metric.fMin,Metric.gMax]

def Box (extra : Bool) (z : ℕ → ℝ) : Prop :=
  ∀ i, (low extra i : ℝ) ≤ z i ∧ z i ≤ (high extra i : ℝ)

def coord (extra : Bool) (i : ℕ) : Expr := k (low extra i)+k (high extra i-low extra i)*v i

noncomputable def unitCoordinates (extra : Bool) (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  (z i-(low extra i : ℝ))/((high extra i : ℝ)-(low extra i : ℝ))

theorem unit_mem {extra : Bool} {z : ℕ → ℝ} (hz : Box extra z) (i : ℕ) :
    0 ≤ unitCoordinates extra z i ∧ unitCoordinates extra z i ≤ 1 := by
  have hd : (0 : ℝ) < (high extra i : ℝ)-(low extra i : ℝ) :=
    sub_pos.mpr (by exact_mod_cast low_lt_high extra i)
  exact ⟨div_nonneg (sub_nonneg.mpr (hz i).1) hd.le,
    (div_le_iff₀ hd).2 (by linarith only [(hz i).2])⟩

@[simp] theorem eval_coord (extra : Bool) (z : ℕ → ℝ) (i : ℕ) :
    (coord extra i).eval (unitCoordinates extra z) = z i := by
  have hd : (high extra i : ℝ)-(low extra i : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt (low_lt_high extra i)))
  simp only [coord,eval_plus,eval_times,eval_k,eval_v,Rat.cast_sub,unitCoordinates]
  field_simp
  ring

def point (extra : Bool) : ℕ → Expr × Expr
  | 0 => (0,coord extra 0)
  | 1 => (coord extra 1,0)
  | 2 => (coord extra 2,0)
  | 3 => (1,coord extra 3)
  | 4 => (1,coord extra 4)
  | 5 => (coord extra 5,1)
  | 6 => (coord extra 6,coord extra 8)
  | 7 => (0,coord extra 7)
  | 8 => (coord extra 9,coord extra 10)
  | 9 => (coord extra 11,coord extra 12)
  | _ => (0,0)

def triangle (extra : Bool) (t : Bracket) : Expr :=
  esarea (point extra t.1) (point extra t.2.1) (point extra t.2.2)

abbrev Quad := ℕ × ℕ × ℕ × ℕ

def quad (extra : Bool) (q : Quad) : Expr :=
  let (a,b,c,d) := q
  triangle extra (a,b,c)+triangle extra (a,c,d)

def signed (sg : Bool) (r : Expr) : Expr := if sg then r else 0-r

def affine (extra : Bool) (i : ℕ) : Expr :=
  let C := coord extra
  if i < 26 then
    if i % 2 = 0 then C (i/2)-k (low extra (i/2)) else k (high extra (i/2))-C (i/2)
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
    | 38 => C 11-C 9-k (2*lowX extra)
    | 39 => C 6-C 9-k (2*lowX extra)
    | _ => 0

inductive Factor
  | affine (i : Fin 40)
  | tri (t : Bracket) (sg : Bool)
  | triOne (t : Bracket) (r : ℕ)
  | triTwo (t : Bracket)
  | quadBoth (q : Quad)
  | spread (q : Quad) (i j : ℕ) (sg : Bool)
  | EP | EL | ER | SUPK
  | AHGFE | BCDEF | DEFGH | HABCD | ABCDE
  | UABCD | UEFGH | UBR | UAEF | UBEF

def Factor.expr (extra : Bool) : Factor → Expr :=
  let C := coord extra
  let T := triangle extra
  let Q := quad extra
  fun v => match v with
  | .affine i => TopThreeFive.affine extra i.val
  | .tri t sg => signed sg (T t)-k σ
  | .triOne t _ => T t-k (3*σ)
  | .triTwo t => T t-k (K*σ)
  | .quadBoth q => Q q-k (8*σ)
  | .spread q i j sg => Q q-k ((29/5)*σ)-signed sg (T (i,j,8)-T (i,j,9))
  | .EP => C 5*(1-C 0)-k (4*σ)
  | .EL => C 7*C 2-k (4*σ)
  | .ER => C 4*(1-C 1)-k (4*σ)
  | .SUPK => C 5*C 5*(C 8-C 0)-C 5*C 6*(1-C 0)-k (K*σ)*(C 5-C 6)
  | .AHGFE => C 5*(1-C 4)+(1-C 5)*(1-C 0-k (11*σ))
  | .BCDEF => C 4*(1-C 5)+(1-C 4)*(1-C 1-k (11*σ))
  | .DEFGH => C 6*(C 7-C 3)+C 8-C 7-k (11*σ)*C 6
  | .HABCD => (C 7-k (11*σ))*(1-C 2)+C 3*C 2
  | .ABCDE => (C 4-k (11*σ))*C 1+C 0*(1-C 1)
  | .UABCD => k (8*σ)-Q (0,1,2,3)
  | .UEFGH => k (8*σ)-Q (4,5,6,7)
  | .UBR => k (9*σ)-C 4*(1-C 1)
  | .UAEF => k (69/100)-T (0,4,5)
  | .UBEF => k (69/100)-T (1,4,5)

end Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive
