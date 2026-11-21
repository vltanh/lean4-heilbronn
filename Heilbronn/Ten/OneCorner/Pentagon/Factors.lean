module

public import Heilbronn.Ten.Certificate
public import Heilbronn.Ten.SignTrace

/-! The box, signed costs, and polynomial factors of the exact-pentagon proof. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.Pentagon

open Cert Cert.Expr SignTrace

def σ : ℚ := 93/1000

def low : ℕ → ℚ
  | 0 | 1 => 823/1000
  | 2 | 3 | 6 | 9 | 10 | 11 | 12 | 13 => σ
  | 4 => 365211/1000000
  | 5 | 7 => 279/1000
  | 8 => 149/500
  | _ => 0

def high : ℕ → ℚ
  | 2 | 3 => 907/1000
  | 4 | 7 | 8 => 157/250
  | 5 => 907/2000
  | 6 | 9 => 27/100
  | _ => 1

noncomputable def coordinates (h c d f : ℝ) (X Y Z P Q : Point) : ℕ → ℝ
  | 0 => h
  | 1 => c
  | 2 => d
  | 3 => f
  | 4 => Y.1
  | 5 => Y.2
  | 6 => Z.1
  | 7 => Z.2
  | 8 => X.1
  | 9 => X.2
  | 10 => P.1
  | 11 => P.2
  | 12 => Q.1
  | 13 => Q.2
  | _ => 0

def Box (z : ℕ → ℝ) : Prop :=
  ∀ i, (low i : ℝ) ≤ z i ∧ z i ≤ (high i : ℝ)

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

theorem low_lt_high (i : ℕ) : low i < high i := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> norm_num [low,high,σ]

def coordinateExpr (i : ℕ) : Expr := k (low i) + k (high i-low i) * v i

noncomputable def unitCoordinates (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  (z i - (low i : ℝ))/((high i : ℝ)-(low i : ℝ))

theorem unitCoordinates_mem {z : ℕ → ℝ} (hz : Box z) (i : ℕ) :
    0 ≤ unitCoordinates z i ∧ unitCoordinates z i ≤ 1 := by
  have hd : (0 : ℝ) < (high i : ℝ)-(low i : ℝ) := sub_pos.mpr (by exact_mod_cast low_lt_high i)
  refine ⟨div_nonneg (sub_nonneg.mpr (hz i).1) hd.le,(div_le_iff₀ hd).2 ?_⟩
  linarith only [(hz i).2]

@[simp] theorem eval_coordinateExpr (z : ℕ → ℝ) (i : ℕ) :
    (coordinateExpr i).eval (unitCoordinates z) = z i := by
  have hd : (high i : ℝ)-(low i : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (low_lt_high i).ne')
  simp only [coordinateExpr,eval_plus,eval_times,eval_k,eval_v,Rat.cast_sub,unitCoordinates]
  field_simp
  ring

def pointExpr : ℕ → Expr × Expr
  | 0 => (0,0)
  | 1 => (0,coordinateExpr 0)
  | 2 => (coordinateExpr 1,0)
  | 3 => (1,coordinateExpr 2)
  | 4 => (coordinateExpr 3,1)
  | 5 => (coordinateExpr 4,coordinateExpr 5)
  | 6 => (coordinateExpr 6,coordinateExpr 7)
  | 7 => (coordinateExpr 8,coordinateExpr 9)
  | 8 => (coordinateExpr 10,coordinateExpr 11)
  | 9 => (coordinateExpr 12,coordinateExpr 13)
  | _ => (0,0)

theorem eval_pointExpr (z : ℕ → ℝ) (i : ℕ) :
    ((pointExpr i).1.eval (unitCoordinates z), (pointExpr i).2.eval (unitCoordinates z)) =
    physicalPoint z i := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [pointExpr,physicalPoint]

def bracketExpr (t : Bracket) : Expr := esarea (pointExpr t.1) (pointExpr t.2.1) (pointExpr t.2.2)

@[simp] theorem eval_bracketExpr (z : ℕ → ℝ) (t : Bracket) :
    (bracketExpr t).eval (unitCoordinates z) = t.eval (physicalPoint z) := by
  rw [bracketExpr,eval_esarea,eval_pointExpr,eval_pointExpr,eval_pointExpr]
  rfl

def signedExpr (positive : Bool) (e : Expr) : Expr := if positive then e else 0-e

def affineExpr (i : ℕ) : Expr :=
  if i < 28 then
    if i % 2 = 0 then coordinateExpr (i/2)-k (low (i/2)) else k (high (i/2))-coordinateExpr (i/2)
  else match i with
  | 28 => coordinateExpr 8-coordinateExpr 9-k (41/200)
  | 29 => coordinateExpr 0+coordinateExpr 1-k (907/500)
  | 30 => coordinateExpr 0-coordinateExpr 2
  | 31 => coordinateExpr 1-coordinateExpr 3
  | 32 => coordinateExpr 4-coordinateExpr 6-k (2*σ)
  | 33 => coordinateExpr 5-coordinateExpr 9-k (2*σ)
  | 34 => coordinateExpr 4-coordinateExpr 5
  | 35 => coordinateExpr 4+coordinateExpr 5-k ((3927/500)*σ)
  | 36 => coordinateExpr 0-k σ
  | 37 => coordinateExpr 1-k σ
  | _ => 0

inductive GlobalSlack
  | M1 | M2 | M3 | M4 | M5 | ED | EF | CAPZXP | CAPZXQ | CAPCDY | CAPHFY | CAPDFY | EPH | EPC | EQH | EQC
  deriving DecidableEq

def GlobalSlack.expr : GlobalSlack → Expr
  | .M1 => coordinateExpr 0*(coordinateExpr 1-coordinateExpr 6)-k ((3927/500)*σ)
  | .M2 => coordinateExpr 1*(coordinateExpr 0-coordinateExpr 9)-k ((3927/500)*σ)
  | .M3 => coordinateExpr 0*coordinateExpr 4+coordinateExpr 1*coordinateExpr 5-k ((3927/500)*σ)
  | .M4 => 0-bracketExpr (1,5,6)-bracketExpr (0,6,7)+bracketExpr (2,5,7)-k ((2427/500)*σ)
  | .M5 => k ((8/5)*σ)-bracketExpr (5,6,7)
  | .ED => coordinateExpr 0*coordinateExpr 0+coordinateExpr 2-coordinateExpr 0
  | .EF => coordinateExpr 1*coordinateExpr 1+coordinateExpr 3-coordinateExpr 1
  | .CAPZXP => k (1-2*σ-15*σ*σ)-bracketExpr (6,7,8)
  | .CAPZXQ => k (1-2*σ-15*σ*σ)-bracketExpr (6,7,9)
  | .CAPCDY => k (1-4*σ+3*σ*σ)-bracketExpr (2,3,5)
  | .CAPHFY => k (1-4*σ+3*σ*σ)+bracketExpr (1,4,5)
  | .CAPDFY => k (1-4*σ+σ*σ)-bracketExpr (3,4,5)
  | .EPH => coordinateExpr 11+coordinateExpr 0*coordinateExpr 0*coordinateExpr 10-coordinateExpr 0
  | .EPC => coordinateExpr 10+coordinateExpr 1*coordinateExpr 1*coordinateExpr 11-coordinateExpr 1
  | .EQH => coordinateExpr 13+coordinateExpr 0*coordinateExpr 0*coordinateExpr 12-coordinateExpr 0
  | .EQC => coordinateExpr 12+coordinateExpr 1*coordinateExpr 1*coordinateExpr 13-coordinateExpr 1

inductive EarSlack
  | HDF1_dmax | CDF1_fmax | CDF_dmin | CDF_fmax | HDF_fmin | HDF_dmax | HCD_dmin | HCF_fmin
  deriving DecidableEq

def EarSlack.expr : EarSlack → Expr
  | .HDF1_dmax => k (1-3*σ)-coordinateExpr 2
  | .CDF1_fmax => k (1-3*σ)-coordinateExpr 3
  | .CDF_dmin => coordinateExpr 2-k (177/250)
  | .CDF_fmax => k (153/500)-coordinateExpr 3
  | .HDF_fmin => coordinateExpr 3-k (177/250)
  | .HDF_dmax => k (153/500)-coordinateExpr 2
  | .HCD_dmin => coordinateExpr 2-k (157/250)
  | .HCF_fmin => coordinateExpr 3-k (157/250)

def triangleCost : ℕ → ℚ
  | 0 => σ
  | 1 => 3*σ
  | 2 => 694/1000
  | _ => 823/1000

def quadCost : ℕ → ℚ
  | 0 => 2*σ
  | 1 => 449/1000
  | 2 => 8*σ
  | 3 => 93/91
  | 4 => 1102/1000
  | 5 => 1517/1000
  | _ => 1646/1000

abbrev QuadLabels := ℕ × ℕ × ℕ × ℕ
abbrev MeshLabels := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def quadExpr : QuadLabels → Expr
  | (a,b,c,d) => bracketExpr (a,b,c)+bracketExpr (a,c,d)

def meshExpr : MeshLabels → Bool → ℕ → Expr
  | (a,b,c,y,z,x), e, j =>
    let w := signedExpr (!e) (bracketExpr (a,b,c))
    match j with
    | 0 => w + signedExpr e (bracketExpr (a,b,z)) - k ((3927/500)*σ)
    | 1 => w - signedExpr e (bracketExpr (a,c,x)) - k ((3927/500)*σ)
    | 2 => w + signedExpr e (bracketExpr (b,c,y)) - k ((3927/500)*σ)
    | _ => k ((8/5)*σ) - signedExpr e (bracketExpr (y,z,x))

/-- Every row factor retains the actual labels of its geometric premise. -/
inductive Factor
  | affine (i : ℕ)
  | global (slack : GlobalSlack)
  | triangle (t : Bracket) (positive : Bool) (inside : List ℕ)
  | quad (q : QuadLabels) (positive : Bool) (inside : List ℕ)
  | drop (coordinate : ℕ) (t : Bracket) (inside : List ℕ)
  | ear (name : EarSlack)
  | mesh (labels : MeshLabels) (orientation : Bool) (i : ℕ)
  | spread (q : QuadLabels) (orientation : Bool) (u v i j : ℕ) (positive : Bool) (r : ℚ)

def Factor.expr : Factor → Expr
  | .affine i => affineExpr i
  | .global g => g.expr
  | .triangle t sg inside => signedExpr sg (bracketExpr t)-k (triangleCost inside.length)
  | .quad q sg inside => signedExpr sg (quadExpr q)-k (quadCost inside.length)
  | .drop i _ inside => coordinateExpr i-k (triangleCost inside.length)
  | .ear g => g.expr
  | .mesh labels sg i => meshExpr labels sg i
  | .spread q orient u v i j sg r =>
    signedExpr orient (quadExpr q)-k (r*σ)+signedExpr sg (bracketExpr (j,u,v)-bracketExpr (i,u,v))

end Heilbronn.Ten.OneCorner.Pentagon
