module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.LongCaps.Bounds

/-! Polynomial certificates for the eight long-cap rows. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.LongCaps

open Cert Cert.Expr
open Heilbronn.Ten.SevenBoundary.SingleExterior.Metric (σ)

def coord (r : Row) (i : ℕ) : Expr := k (lower r i)+k (upper r i-lower r i)*v i

noncomputable def unitCoordinates (r : Row) (u : ℕ → ℝ) (i : ℕ) : ℝ :=
  (u i-(lower r i : ℝ))/((upper r i : ℝ)-(lower r i : ℝ))

theorem unit_mem {r : Row} {u : ℕ → ℝ}
    (h : ∀ i, (lower r i : ℝ) ≤ u i ∧ u i ≤ (upper r i : ℝ)) (i : ℕ) :
    0 ≤ unitCoordinates r u i ∧ unitCoordinates r u i ≤ 1 := by
  have hd : (0:ℝ) < (upper r i : ℝ)-(lower r i : ℝ) :=
    sub_pos.mpr (by exact_mod_cast lower_lt_upper r i)
  exact ⟨div_nonneg (sub_nonneg.mpr (h i).1) hd.le,
    (div_le_iff₀ hd).2 (by linarith only [(h i).2])⟩

@[simp] theorem eval_coord (r : Row) (u : ℕ → ℝ) (i : ℕ) :
    (coord r i).eval (unitCoordinates r u) = u i := by
  have hd : (upper r i : ℝ)-(lower r i : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt (lower_lt_upper r i)))
  simp only [coord,eval_plus,eval_times,eval_k,eval_v,Rat.cast_sub,unitCoordinates]
  field_simp
  ring

def point (r : Row) : ℕ → Expr × Expr
  | 0 => (0,coord r 0)
  | 1 => (coord r 1,0)
  | 2 => (coord r 2,0)
  | 3 => (1,coord r 3)
  | 4 => (1,coord r 4)
  | 5 => (coord r 5,1)
  | 6 => (coord r 6,coord r 8)
  | 7 => (0,coord r 7)
  | _ => (0,0)

def tri (r : Row) (i j l : Fin 8) : Expr :=
  esarea (point r i.val) (point r j.val) (point r l.val)

def quad (r : Row) (i j k l : Fin 8) : Expr := tri r i j k+tri r i k l

def affine (r : Row) (i : ℕ) : Expr :=
  let C := coord r
  if i < 18 then
    if i % 2 = 0 then C (i/2)-k (lower r (i/2)) else k (upper r (i/2))-C (i/2)
  else match i with
    | 18 => C 7-C 0-k σ
    | 19 => k (697/790)-C 7+C 0
    | 20 => C 4-C 3-k σ
    | 21 => k (697/790)-C 4+C 3
    | 22 => C 2-C 1-k (117/1000)
    | 23 => k (79/100)-C 2+C 1
    | 24 => C 5-C 1
    | 25 => C 2-C 5
    | 26 => C 5-C 6
    | 27 => C 7-C 3
    | 28 => C 4-C 0
    | 29 => C 8-C 7-k σ
    | 30 => C 4-C 7
    | _ => 0

inductive Factor
  | affine (i : Fin 31)
  | triangle (i j l : Fin 8)
  | BAD | EP | EL | ER | SUP
  | AHGFE | BCDEF | DEFGH | HABCD | ABCDE
  | UABCD | UCDEF | UGHAB | UBR | UAEF | UDGH
  | earAGH | earCDE | earFGH | pairBL | pairBR | pairTL

def Factor.expr (r : Row) : Factor → Expr :=
  let C := coord r
  let T := tri r
  let A := quad r
  let Cost := C 5*C 5*(C 8-C 0)-C 5*C 6*(1-C 0)
  fun v => match v with
  | .affine i => LongCaps.affine r i.val
  | .triangle i j l => T i j l-k σ
  | .BAD => let (i,j,l) := r.triangle; T i j l-k t₀
  | .EP => C 5*(1-C 0)-k (4*σ)
  | .EL => C 7*C 2-k (4*σ)
  | .ER => C 4*(1-C 1)-k (4*σ)
  | .SUP => Cost-k (4*σ)*(C 5-C 6)
  | .AHGFE => C 5*(1-C 4)+(1-C 5)*(1-C 0-k (11*σ))
  | .BCDEF => C 4*(1-C 5)+(1-C 4)*(1-C 1-k (11*σ))
  | .DEFGH => C 6*(C 7-C 3)+C 8-C 7-k (11*σ)*C 6
  | .HABCD => (C 7-k (11*σ))*(1-C 2)+C 3*C 2
  | .ABCDE => (C 4-k (11*σ))*C 1+C 0*(1-C 1)
  | .UABCD => k (8*σ)-A 0 1 2 3
  | .UCDEF => k (8*σ)-A 2 3 4 5
  | .UGHAB => k (8*σ)-A 6 7 0 1
  | .UBR => k (9*σ)-C 4*(1-C 1)
  | .UAEF => k t₀-T 0 4 5
  | .UDGH => k t₀-T 3 6 7
  | .earAGH => k (121/250)-T 0 6 7
  | .earCDE => k (121/250)-T 2 3 4
  | .earFGH => k (121/250)-T 5 6 7
  | .pairBL => C 7*C 2-T 0 1 2-T 0 1 7-k (2*σ)
  | .pairBR => C 4*(1-C 1)-T 1 2 3-T 2 3 4-k (2*σ)
  | .pairTL => Cost-(C 5-C 6)*(T 0 6 7+T 5 6 7+k (2*σ))

end Heilbronn.Ten.SevenBoundary.SingleExterior.LongCaps
