module

public import Heilbronn.Ten.OneCorner.Pentagon.LowerBounds
public import Heilbronn.Ten.Corners.EndpointSeven
public import Heilbronn.Ten.Hulls.SquareQuadrilateralThree

/-! The two endpoint strips and the quadrilateral through an upper point. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.Pentagon

open Nine.CornerFamilies (lowerTriangle)
open Nine.SixBoundary (transpose triangleArea_transpose)
open Nine.QuadrilateralHull (InQuad ConvexQuad quadArea)

private theorem transpose_inside {A B C L : Point} (h : InTriangle L A B C) :
    InTriangle (transpose L) (transpose A) (transpose C) (transpose B) := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  simp only [InTriangle, transpose, sarea] at *
  exact ⟨by linarith only [h₃], by linarith only [h₂], by linarith only [h₁]⟩

section
variable {h c : ℝ} {X Y Z R : Point}

private theorem endpointH (hh : 0 < h) (hc : 0 < c) (hhc : h*c ≤ 1)
    (hR : 0 ≤ R.1 ∧ 0 ≤ R.2)
    (hX : InTriangle X (0,0) (c,0) (0,h))
    (hY : InTriangle Y (0,0) (c,0) (0,h))
    (hZ : InTriangle Z (0,0) (c,0) (0,h))
    (hmin : 93/2000 ≤ minTriangleArea ![(0,0),(0,h),(c,0),X,Y,Z,R]) :
    h < R.2+h^2*R.1 := by
  by_contra! hbound
  let T : Point → Point := affineMap h h⁻¹ 0 h⁻¹ 0 0
  have he : h * h⁻¹ = 1 := mul_inv_cancel₀ hh.ne'
  have inside {L : Point} (h₁ : 0 ≤ L.1) (h₂ : 0 ≤ L.2) (h₃ : L.2+h^2*L.1 ≤ h) :
      T L ∈ lowerTriangle := by
    change 0 ≤ 0 * L.1 + h⁻¹ * L.2 + 0 ∧
      0 * L.1 + h⁻¹ * L.2 + 0 ≤ h * L.1 + h⁻¹ * L.2 + 0 ∧
      h * L.1 + h⁻¹ * L.2 + 0 ≤ 1
    simp only [zero_mul,zero_add,add_zero]
    refine ⟨mul_nonneg (inv_nonneg.mpr hh.le) h₂,
      le_add_of_nonneg_left (mul_nonneg hh.le h₁), ?_⟩
    apply le_of_mul_le_mul_left _ hh
    calc
      h * (h * L.1 + h⁻¹ * L.2) = L.2 + h^2 * L.1 := by linear_combination L.2*he
      _ ≤ h * 1 := by simpa using h₃
  have old {L : Point} (hL : InTriangle L (0,0) (c,0) (0,h)) : T L ∈ lowerTriangle := by
    have hx : 0 ≤ L.1 := by
      apply nonneg_of_mul_nonneg_right _ hh
      have hp := hL.2.2.le
      simpa [sarea] using hp
    have hy : 0 ≤ L.2 := by
      apply nonneg_of_mul_nonneg_right _ hc
      have hp := hL.1.le
      simpa [sarea] using hp
    have hk : h * L.1 + c * L.2 ≤ h*c := by
      have hp := hL.2.1.le
      simp only [sarea] at hp
      linarith only [hp]
    apply inside hx hy
    apply le_of_mul_le_mul_left _ hc
    nlinarith only [hk, mul_nonneg (sub_nonneg.mpr hhc) (mul_nonneg hh.le hx)]
  let U : Fin 7 → Point := ![(0,0),(0,h),(c,0),X,Y,Z,R]
  have ht : ∀ j, (T ∘ U) j ∈ lowerTriangle := by
    intro j
    fin_cases j
    · apply inside (L := (0,0)) le_rfl le_rfl
      simpa using hh.le
    · exact inside (L := (0,h)) le_rfl hh.le (by simp)
    · exact inside (L := (c,0)) hc.le le_rfl (by
        dsimp only
        nlinarith only [mul_nonneg (sub_nonneg.mpr hhc) hh.le])
    · exact old hX
    · exact old hY
    · exact old hZ
    · exact inside hR.1 hR.2 hbound
  have hz : (T ∘ U) 0 = (0,0) := by change T (0,0) = _; simp [T,affineMap]
  have hh' : (T ∘ U) 1 = (1,1) := by
    change T (0,h) = _
    simp [T,affineMap,inv_mul_cancel₀ hh.ne']
  have hlt := EndpointSeven.endpoint_seven (T ∘ U) ht 0 1 hz hh'
  dsimp only [T] at hlt
  rw [minTriangleArea_affineMap] at hlt
  simpa [he] using (not_lt_of_ge hmin : ¬ minTriangleArea U < 93/2000) <|
    (by simpa [he] using hlt : minTriangleArea U < 93/2000)

/-- The free point must avoid the two triangles of doubled area one
that contain the six actual lower points. -/
theorem endpoint_bounds (hh : 0 < h) (hc : 0 < c) (hhc : h*c ≤ 1)
    (hR : 0 ≤ R.1 ∧ 0 ≤ R.2)
    (hX : InTriangle X (0,0) (c,0) (0,h))
    (hY : InTriangle Y (0,0) (c,0) (0,h))
    (hZ : InTriangle Z (0,0) (c,0) (0,h))
    (hmin : 93/2000 ≤ minTriangleArea ![(0,0),(0,h),(c,0),X,Y,Z,R]) :
    h < R.2+h^2*R.1 ∧ c < R.1+c^2*R.2 := by
  refine ⟨endpointH hh hc hhc hR hX hY hZ hmin, ?_⟩
  let old : Fin 7 → Point := ![(0,0),(0,h),(c,0),X,Y,Z,R]
  let new : Fin 7 → Point := ![(0,0),(0,c),(h,0),transpose X,transpose Y,transpose Z,transpose R]
  have e : new = transpose ∘ (old ∘ Equiv.swap 1 2) := by funext j; fin_cases j <;> rfl
  have hm : 93/2000 ≤ minTriangleArea new := by
    rw [e,minTriangleArea_comp_of_area _ _ triangleArea_transpose,minTriangleArea_comp_perm]
    exact hmin
  exact endpointH hc hh (by simpa only [mul_comm c h] using hhc) ⟨hR.2,hR.1⟩
    (transpose_inside hX) (transpose_inside hY) (transpose_inside hZ) hm

end

section
variable {h c d f : ℝ} {X Y Z P Q : Point}

local notation "V" => config h c d f ![X,Y,Z,P,Q]
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)

theorem LowerCore.endpoint_slacks (W : LowerCore h c d f X Y Z P Q) {i : Fin 10}
    (hi : i = 2 ∨ i = 3 ∨ i = 8 ∨ i = 9) :
    h < (V i).2+h^2*(V i).1 ∧ c < (V i).1+c^2*(V i).2 := by
  have hh := W.anchors.1.trans_le W.anchors.2.1
  have hc := W.anchors.2.2.2.1.trans_le W.anchors.2.2.2.2.1
  have hhc : h*c ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr W.anchors.2.2.1.le) hc.le, W.anchors.2.2.2.2.2]
  have hmin : 93/2000 ≤ minTriangleArea ![O,H,C,X,Y,Z,V i] := by
    rcases hi with rfl | rfl | rfl | rfl
    · exact min_sub W.clearance _ ![0,4,1,5,6,7,2] (by decide) (by decide) (by intro j; fin_cases j <;> rfl)
    · exact min_sub W.clearance _ ![0,4,1,5,6,7,3] (by decide) (by decide) (by intro j; fin_cases j <;> rfl)
    · exact min_sub W.clearance _ ![0,4,1,5,6,7,8] (by decide) (by decide) (by intro j; fin_cases j <;> rfl)
    · exact min_sub W.clearance _ ![0,4,1,5,6,7,9] (by decide) (by decide) (by intro j; fin_cases j <;> rfl)
  exact endpoint_bounds hh hc hhc ⟨(W.square i).1,(W.square i).2.2.1⟩
    W.lowerMesh.x_in W.lowerMesh.y_in W.lowerMesh.z_in hmin

theorem Core.endpoint_slacks (W : Core h c d f X Y Z P Q) {i : Fin 10}
    (hi : i = 2 ∨ i = 3 ∨ i = 8 ∨ i = 9) :
    h < (V i).2+h^2*(V i).1 ∧ c < (V i).1+c^2*(V i).2 :=
  W.lowerCore.endpoint_slacks hi


end

end Heilbronn.Ten.OneCorner.Pentagon
