module

public import Heilbronn.Ten.OneCorner.TwoLowerSideTop.LocalFactors

/-! Two lower points, one side-cap point and two top-cap points. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerSideTop

open Cover SignTrace

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factors_checked (r : Row) :
    (factors r).all (factorOK r (completed r)) = true := by
  cases r <;> decide +kernel

theorem RowFrame.excluded {h c d f : ℝ} {Y Z P Q R : Point} {r : Row}
    (S : RowFrame h c d f Y Z P Q R r) : False := by
  have h := applyTrace_sound S.start_signs (trace_checked r)
  refine row_false r S.box ?_
  intro f hf
  exact S.factor_nonnegative h (List.all_eq_true.mp (factors_checked r) _ hf)

/-- With two lower points, an occupied side cap excludes a pair in the top cap. -/
theorem minTriangleArea_lt_of_right {h c d f : ℝ} {X : Fin 5 → Point}
    (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hl : 1 < cellCount h c d f X .lower) (hr : 0 < cellCount h c d f X .right)
    (ht : 1 < cellCount h c d f X .top) : minTriangleArea (config h c d f X) < 93/2000 := by
  by_contra! hm
  obtain ⟨h,c,d,f,Y,Z,P,Q,R,side,S⟩ := exists_frame ha hs hm hl hr ht
  obtain ⟨r,T⟩ := S.choose_row
  exact T.excluded

end Heilbronn.Ten.OneCorner.TwoLowerSideTop
