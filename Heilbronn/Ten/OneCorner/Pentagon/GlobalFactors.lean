module

public import Heilbronn.Ten.OneCorner.Pentagon.FanBounds

/-! The globally nonnegative polynomial factors for every pentagon leaf. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.Pentagon

open Cert Expr SignTrace

local notation "s" => (93 / 1000 : ℝ)

section
variable {h c d f : ℝ} {X Y Z P Q : Point}

local notation "g" => coordinates h c d f X Y Z P Q
local notation "U" => unitCoordinates g
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

theorem LowerCore.affine_nonnegative (W : LowerCore h c d f X Y Z P Q) (huv : Y.2 ≤ Y.1) (i : ℕ) :
    0 ≤ (affineExpr i).eval U := by
  obtain ⟨hb,hxa,hsc,huz,hva,huvsum⟩ := W.box_affine huv
  unfold affineExpr
  by_cases hi : i < 28
  · simp only [hi, ite_true]
    split
    · simpa using sub_nonneg.mpr (hb (i / 2)).1
    · simpa using sub_nonneg.mpr (hb (i / 2)).2
  · simp only [hi, ite_false]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
    · change 0 ≤ (coordinateExpr 8-coordinateExpr 9-k (41/200)).eval U
      norm_num [coordinates]
      linarith only [hxa]
    · change 0 ≤ (coordinateExpr 0+coordinateExpr 1-k (907/500)).eval U
      norm_num [coordinates]
      linarith only [hsc]
    · change 0 ≤ (coordinateExpr 0-coordinateExpr 2).eval U
      simpa [coordinates] using sub_nonneg.mpr W.anchors.2.1
    · change 0 ≤ (coordinateExpr 1-coordinateExpr 3).eval U
      simpa [coordinates] using sub_nonneg.mpr W.anchors.2.2.2.2.1
    · change 0 ≤ (coordinateExpr 4-coordinateExpr 6-k (2*σ)).eval U
      norm_num [coordinates,σ]
      linarith only [huz]
    · change 0 ≤ (coordinateExpr 5-coordinateExpr 9-k (2*σ)).eval U
      norm_num [coordinates,σ]
      linarith only [hva]
    · change 0 ≤ (coordinateExpr 4-coordinateExpr 5).eval U
      simpa [coordinates] using sub_nonneg.mpr huv
    · change 0 ≤ (coordinateExpr 4+coordinateExpr 5-k ((3927/500)*σ)).eval U
      norm_num [coordinates,σ]
      linarith only [huvsum]
    · change 0 ≤ (coordinateExpr 0-k σ).eval U
      have hh := (hb 0).1
      norm_num [low, coordinates, σ] at hh ⊢
      linarith only [hh]
    · change 0 ≤ (coordinateExpr 1-k σ).eval U
      have hc := (hb 1).1
      norm_num [low, coordinates, σ] at hc ⊢
      linarith only [hc]
    · split
      all_goals first | omega | simp

/-- Sections 2–5 give all of the globally nonnegative factors. -/
theorem LowerCore.global_nonnegative (W : LowerCore h c d f X Y Z P Q) (huv : Y.2 ≤ Y.1)
    (i : GlobalSlack) : 0 ≤ i.expr.eval U := by
  have hb := (W.box_affine huv).1
  obtain ⟨h₁,h₂,h₃,h₄,h₅,-⟩ := W.lower_factors
  have eD : h < d+h^2 := by
    have he : h < d+h^2*1 := (W.endpoint_slacks (i := 2) (by decide)).1
    simpa using he
  have eF : c < f+c^2 := by
    have he : c < f+c^2*1 := (W.endpoint_slacks (i := 3) (by decide)).2
    simpa using he
  have ep : h < P.2+h^2*P.1 ∧ c < P.1+c^2*P.2 := W.endpoint_slacks (i := 8) (by decide)
  have eq : h < Q.2+h^2*Q.1 ∧ c < Q.1+c^2*Q.2 := W.endpoint_slacks (i := 9) (by decide)
  have hp := (W.lower_upper_zx hb (show P ∈ unitSquare from W.square 8) W.upperP).2
  have hq := (W.lower_upper_zx hb (show Q ∈ unitSquare from W.square 9) W.upperQ).2
  have ⟨hy₁,hy₂,hy₃⟩ := W.y_fan_bounds hb
  cases i <;> norm_num [GlobalSlack.expr,σ,coordinates,Bracket.eval,physicalPoint]
  · linarith only [h₁]
  · linarith only [h₂]
  · linarith only [h₃]
  · linarith only [h₄]
  · linarith only [h₅]
  · nlinarith only [eD]
  · nlinarith only [eF]
  · linarith only [hp]
  · linarith only [hq]
  · linarith only [hy₁]
  · linarith only [hy₂]
  · linarith only [hy₃]
  · nlinarith only [ep.1]
  · nlinarith only [ep.2]
  · nlinarith only [eq.1]
  · nlinarith only [eq.2]

theorem Core.affine_nonnegative (W : Core h c d f X Y Z P Q) (huv : Y.2 ≤ Y.1) (i : ℕ) :
    0 ≤ (affineExpr i).eval U :=
  W.lowerCore.affine_nonnegative huv i

theorem Core.global_nonnegative (W : Core h c d f X Y Z P Q) (huv : Y.2 ≤ Y.1)
    (i : GlobalSlack) : 0 ≤ i.expr.eval U :=
  W.lowerCore.global_nonnegative huv i


end

end Heilbronn.Ten.OneCorner.Pentagon
