module

public import Heilbronn.Ten.OneCorner.TwoLowerSideTop.Geometry

/-! Evaluation and nonnegativity of the common two-lower factors in an arbitrary box. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerSideTop

open Cover SignTrace Cert Expr
open Pentagon (σ)

local notation "s" => (93/1000 : ℝ)

@[simp] theorem eval_x (bounds : Endpoints) (z : ℕ → ℝ)
    (width : ∀ i, (bounds i).1 < (bounds i).2) (i : ℕ) :
    (point bounds i).1.eval (unitCoordinates bounds z) = (physicalPoint z i).1 := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [point, physicalPoint, width]

@[simp] theorem eval_y (bounds : Endpoints) (z : ℕ → ℝ)
    (width : ∀ i, (bounds i).1 < (bounds i).2) (i : ℕ) :
    (point bounds i).2.eval (unitCoordinates bounds z) = (physicalPoint z i).2 := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [point, physicalPoint, width]

@[simp] theorem eval_bracket (bounds : Endpoints) (z : ℕ → ℝ)
    (width : ∀ i, (bounds i).1 < (bounds i).2) (t : Bracket) :
    (bracket bounds t).eval (unitCoordinates bounds z) = t.eval (physicalPoint z) := by
  simp [bracket,Bracket.eval,sarea,eval_x bounds z width,eval_y bounds z width]

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "z" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint z
local notation "U" => unitCoordinates
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)
theorem LowerFrame.affine_nonnegative (S : LowerFrame h c d f Y Z P Q R)
    {bounds : Endpoints} (hbox : Box bounds z) (width : ∀ i, (bounds i).1 < (bounds i).2) (i : ℕ) :
    0 ≤ (affineExpr bounds i).eval (U bounds z) := by
  have lo := S.lower_slacks
  have ha := S.anchors
  unfold affineExpr
  by_cases hi : i < 28
  · simp only [if_pos hi]
    split
    · simpa [width] using sub_nonneg.mpr (hbox (i/2)).1
    · simpa [width] using sub_nonneg.mpr (hbox (i/2)).2
  · simp only [if_neg hi]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
    have a (t b u k : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) (hk : 0 ≤ k) (h : k ≤ t*(b-u)) : k ≤ b-u := by
      have hu := nonneg_of_mul_nonneg_right (hk.trans h) ht
      nlinarith only [h,mul_nonneg (sub_nonneg.mpr ht₁) hu]
    have hh := ha.1.trans_le ha.2.1
    have hc := ha.2.2.2.1.trans_le ha.2.2.2.2.1
    have e₁ := a h Y.1 Z.1 (2*s) hh ha.2.2.1.le (by norm_num) lo.ray_gap
    have e₂ := a h c Y.1 (2*s) hh ha.2.2.1.le (by norm_num) lo.roomYx
    have e₃ := a c h Y.2 (4*s) hc ha.2.2.2.2.2.le (by norm_num) lo.roomYy
    have e₄ := a h c Z.1 (2*s) hh ha.2.2.1.le (by norm_num) lo.roomZx
    have e₅ := a c h Z.2 (2*s) hc ha.2.2.2.2.2.le (by norm_num) lo.roomZy
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> norm_num [width,coordinates,σ] <;>
      first | exact ha.2.1 | exact ha.2.2.2.2.1 |
        linarith only [e₁] | linarith only [e₂] | linarith only [e₃] |
        linarith only [e₄] | linarith only [e₅] |
        linarith only [lo.sumY] | linarith only [lo.sumZ] |
        split <;> first | omega | simp

end

end Heilbronn.Ten.OneCorner.TwoLowerSideTop
