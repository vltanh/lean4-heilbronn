module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.Metric.Factors
public import Heilbronn.Ten.SignTrace.Interpolation

/-! Polynomial factors for the eighteen polynomial rows of the AB/EF line class. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.CornerLine

open Cert Cert.Expr
open SignTrace

abbrev σ : ℚ := Metric.σ
abbrev eta : ℚ := Metric.eta
abbrev ell : ℚ := Metric.ell

def K : ℚ := 149/20

def low : ℕ → ℚ
  | 9 => Metric.xMin
  | 10 => eta
  | 11 => Metric.xMin+2*σ
  | 12 => eta+2*σ
  | i => Metric.low i

def high : ℕ → ℚ
  | 6 => 3/5
  | 9 => 1-ell-2*σ
  | 10 => 1-3*σ
  | 11 => 1-ell
  | 12 => 1-σ
  | i => Metric.high i

theorem low_lt_high (i : ℕ) : low i < high i := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    norm_num [low,high,σ,eta,ell,Metric.low,Metric.high,Metric.eta,Metric.ell,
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

def point : ℕ → Expr × Expr
  | 0 => (0,coord 0)
  | 1 => (coord 1,0)
  | 2 => (coord 2,0)
  | 3 => (1,coord 3)
  | 4 => (1,coord 4)
  | 5 => (coord 5,1)
  | 6 => (coord 6,coord 8)
  | 7 => (0,coord 7)
  | 8 => (coord 9,coord 10)
  | 9 => (coord 11,coord 12)
  | _ => (0,0)

def triangle (t : Bracket) : Expr :=
  esarea (point t.1) (point t.2.1) (point t.2.2)

abbrev Quad := ℕ × ℕ × ℕ × ℕ

def quad (q : Quad) : Expr :=
  let (a,b,c,d) := q
  triangle (a,b,c)+triangle (a,c,d)

def signed (sg : Bool) (r : Expr) : Expr := if sg then r else 0-r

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
    | 38 => C 11-C 9-k (2*σ)
    | 39 => C 12-C 10-k (2*σ)
    | _ => 0

inductive Factor
  | affine (i : Fin 40)
  | tri (t : Bracket) (sg : Bool)
  | triOne (t : Bracket) (r : ℕ)
  | triTwo (t : Bracket)
  | quadBoth (q : Quad)
  | spread (q : Quad) (i j : ℕ) (sg : Bool)
  | EP | EL | ER | SUP | ELK
  | AHGFE | BCDEF | DEFGH | HABCD | ABCDE
  | UABCD | UCDEF | UGHAB | UAEF | UABE
  | strongAE | strongBF

def Factor.expr : Factor → Expr :=
  let C := coord
  let T := triangle
  let Q := quad
  fun v => match v with
  | .affine i => CornerLine.affine i.val
  | .tri t sg => signed sg (T t)-k σ
  | .triOne t _ => T t-k (3*σ)
  | .triTwo t => T t-k (K*σ)
  | .quadBoth q => Q q-k (8*σ)
  | .spread q i j sg => Q q-k ((29/5)*σ)-signed sg (T (i,j,8)-T (i,j,9))
  | .EP => C 5*(1-C 0)-k (4*σ)
  | .EL => C 7*C 2-k (4*σ)
  | .ER => C 4*(1-C 1)-k (4*σ)
  | .SUP => C 5*C 5*(C 8-C 0)-C 5*C 6*(1-C 0)-k (4*σ)*(C 5-C 6)
  | .ELK => C 7*C 2-k (K*σ)
  | .AHGFE => C 5*(1-C 4)+(1-C 5)*(1-C 0-k (11*σ))
  | .BCDEF => C 4*(1-C 5)+(1-C 4)*(1-C 1-k (11*σ))
  | .DEFGH => C 6*(C 7-C 3)+C 8-C 7-k (11*σ)*C 6
  | .HABCD => (C 7-k (11*σ))*(1-C 2)+C 3*C 2
  | .ABCDE => (C 4-k (11*σ))*C 1+C 0*(1-C 1)
  | .UABCD => k (8*σ)-Q (0,1,2,3)
  | .UCDEF => k (8*σ)-Q (2,3,4,5)
  | .UGHAB => k (8*σ)-Q (6,7,0,1)
  | .UAEF => k (69/100)-T (0,4,5)
  | .UABE => k (69/100)-T (0,1,4)
  | .strongAE => 1-(C 4-C 0)*(C 5-C 1)-k (6*σ)-
      (C 12-C 10-(C 4-C 0)*(C 11-C 9))
  | .strongBF => 1-(C 4-C 0)*(C 5-C 1)-k (6*σ)-
      (C 11-C 9-(C 5-C 1)*(C 12-C 10))

end Heilbronn.Ten.SevenBoundary.SingleExterior.CornerLine
