module

public import Heilbronn.Ten.Certificate
public import Heilbronn.Ten.SignTrace
public import Heilbronn.Ten.OneCorner.Pentagon.Factors

/-! Cubic factor expressions for the four side and top-pair cases. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerSideTop

open Cert Expr SignTrace
open Pentagon (σ triangleCost quadCost QuadLabels)

inductive Row
  | RTTm | RTTp | TTLm | TTLp
  deriving DecidableEq

def Row.right : Row → Bool
  | .RTTm | .RTTp => true
  | _ => false

def Row.inner : Row → ℕ
  | .RTTm => 8
  | .RTTp => 9
  | .TTLm => 7
  | .TTLp => 8

def Row.outer : Row → ℕ
  | .RTTm => 9
  | .RTTp => 8
  | .TTLm => 8
  | .TTLp => 7

noncomputable def coordinates (h c d f : ℝ) (Y Z P Q R : Point) : ℕ → ℝ
  | 0 => h
  | 1 => c
  | 2 => d
  | 3 => f
  | 4 => Y.1
  | 5 => Y.2
  | 6 => Z.1
  | 7 => Z.2
  | 8 => P.1
  | 9 => P.2
  | 10 => Q.1
  | 11 => Q.2
  | 12 => R.1
  | 13 => R.2
  | _ => 0

noncomputable def physicalPoint (z : ℕ → ℝ) : ℕ → Point
  | 0 => (0,0)
  | 1 => (0,z 0)
  | 2 => (z 1,0)
  | 3 => (1,z 2)
  | 4 => (z 3,1)
  | 5 => (z 4,z 5)
  | 6 => (z 6,z 7)
  | 7 => (z 8,z 9)
  | 8 => (z 10,z 11)
  | 9 => (z 12,z 13)
  | _ => (0,0)

abbrev Endpoints := ℕ → ℚ × ℚ

def Box (bound : Endpoints) (z : ℕ → ℝ) : Prop :=
  ∀ i, ((bound i).1 : ℝ) ≤ z i ∧ z i ≤ ((bound i).2 : ℝ)

def coord (bound : Endpoints) (i : ℕ) : Expr :=
  k (bound i).1+k ((bound i).2-(bound i).1)*v i

noncomputable def unitCoordinates (bound : Endpoints) (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  (z i-((bound i).1 : ℝ))/(((bound i).2 : ℝ)-(bound i).1)

theorem unit_mem {bound : Endpoints} {z : ℕ → ℝ} (hb : Box bound z)
    (hwidth : ∀ i, (bound i).1 < (bound i).2) (i : ℕ) :
    0 ≤ unitCoordinates bound z i ∧ unitCoordinates bound z i ≤ 1 := by
  have hpos : (0:ℝ) < ((bound i).2 : ℝ)-(bound i).1 :=
    sub_pos.mpr (by exact_mod_cast hwidth i)
  exact ⟨div_nonneg (sub_nonneg.mpr (hb i).1) hpos.le,
    (div_le_iff₀ hpos).2 (by linarith only [(hb i).2])⟩

@[simp] theorem coord_eval (bound : Endpoints) (z : ℕ → ℝ)
    (hwidth : ∀ i, (bound i).1 < (bound i).2) (i : ℕ) :
    (coord bound i).eval (unitCoordinates bound z) = z i := by
  have hn : ((bound i).2 : ℝ)-(bound i).1 ≠ 0 :=
    (sub_pos.mpr (by exact_mod_cast hwidth i)).ne'
  simp only [coord,eval_plus,eval_k,eval_times,eval_v,Rat.cast_sub,unitCoordinates]
  field_simp
  ring

def point (bound : Endpoints) : ℕ → Expr × Expr
  | 0 => (0,0)
  | 1 => (0,coord bound 0)
  | 2 => (coord bound 1,0)
  | 3 => (1,coord bound 2)
  | 4 => (coord bound 3,1)
  | 5 => (coord bound 4,coord bound 5)
  | 6 => (coord bound 6,coord bound 7)
  | 7 => (coord bound 8,coord bound 9)
  | 8 => (coord bound 10,coord bound 11)
  | 9 => (coord bound 12,coord bound 13)
  | _ => (0,0)

def bracket (bound : Endpoints) (t : Bracket) : Expr :=
  let a := point bound t.1
  let b := point bound t.2.1
  let c := point bound t.2.2
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

def withSign (sg : Bool) (e : Expr) : Expr := if sg then e else 0-e

def affineExpr (bound : Endpoints) (i : ℕ) : Expr :=
  let C := coord bound
  if i < 28 then
    if i % 2 = 0 then C (i/2)-k (bound (i/2)).1 else k (bound (i/2)).2-C (i/2)
  else match i with
  | 28 => C 0-C 2
  | 29 => C 1-C 3
  | 30 => C 4-C 6-k (2*σ)
  | 31 => C 1-C 4-k (2*σ)
  | 32 => C 0-C 5-k (4*σ)
  | 33 => C 1-C 6-k (2*σ)
  | 34 => C 0-C 7-k (2*σ)
  | 35 => k (1-σ)-C 4-C 5
  | 36 => k (1-σ)-C 6-C 7
  | _ => 0

inductive Factor
  | affine (i : ℕ)
  | lower | fan | topCount | leftSupport
  | triangle (t : Bracket) (sg : Bool) (inside : List ℕ)
  | quad (q : QuadLabels) (inside : List ℕ)
  | drop (vertical : Bool) (r i : ℕ)
  | side (left vertical : Bool) (r : ℕ)
  | top (vertical projected : Bool) (r : ℕ) (inside : List ℕ)
  | barycentric (vertical upper : Bool) (i t : ℕ)

def Factor.expr (bound : Endpoints) : Factor → Expr
  | .affine i => affineExpr bound i
  | .lower => coord bound 0*coord bound 1-k (347/500)
  | .fan => coord bound 0*coord bound 4-k (3*σ)
  | .topCount => (k 1-coord bound 2)*(k 1-coord bound 3)-k (3*σ)
  | .leftSupport => coord bound 3*coord bound 0*(k 1-coord bound 0)-k σ
  | .triangle t sg ps => withSign sg (bracket bound t)-k (triangleCost ps.length)
  | .quad (a,b,c,d) ps => bracket bound (a,b,c)+bracket bound (a,c,d)-k (quadCost ps.length)
  | .drop vertical r _ => (if vertical then (point bound r).2 else (point bound r).1)-k (3*σ)
  | .side left vertical r =>
    let (x,y) := point bound r
    let C := coord bound
    (if left then (if vertical then y-C 0 else C 3-x)
     else (if vertical then C 2-y else x-C 1))-k σ
  | .top vertical projected r ps =>
    let (x,y) := point bound r
    let d := coord bound 2
    let f := coord bound 3
    let drop := if vertical then y-d else x-f
    let width := if vertical then k 1-f else k 1-d
    (if projected then width*drop else drop)-k (triangleCost ps.length)
  | .barycentric vertical upper i t =>
    let x := if vertical then (point bound i).2 else (point bound i).1
    let y := if vertical then (point bound t).2 else (point bound t).1
    let c := coord bound (if vertical then 2 else 3)
    if upper then k 2+c+y-k 4*x else k 4*x-k 1-k 2*c-y

end Heilbronn.Ten.OneCorner.TwoLowerSideTop
