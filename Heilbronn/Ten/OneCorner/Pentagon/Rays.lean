module

public import Heilbronn.Ten.OneCorner.Pentagon.InitialSigns

/-! Ray order, the two endpoint triangles and the signs beyond the lower mesh. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.Pentagon

open Nine.SixBoundary (transpose)
open Nine.CornerFamilies (mesh_ccw)

section
variable {h c d f : ℝ} {X Y Z P Q R L : Point}
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)

theorem LowerCore.ray_order (S : LowerCore h c d f X Y Z P Q) :
    0 < sarea O X Y ∧ 0 < sarea O Y Z := by
  have hO : 0 < sarea H O C := by
    have hh := S.anchors.1.trans_le S.anchors.2.1
    have hc := S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1
    simpa [sarea] using mul_pos hh hc
  obtain ⟨_,_,_,_,_,_,_,_,h₁,_,_,h₂,_⟩ := mesh_ccw hO S.lower_mesh
  exact ⟨h₁,h₂⟩

/-- In the positive quadrant, angular order is transitive. -/
theorem ray_trans {A B T : Point} (ha : 0 < A.1) (hb : 0 ≤ B.1) (ht : 0 ≤ T.1)
    (hAB : 0 < sarea O A B) (hBT : 0 < sarea O B T) :
    0 < sarea O A T := by
  have e : B.1*sarea O A T = A.1*sarea O B T + T.1*sarea O A B := by
    simp only [sarea]
    ring
  apply pos_of_mul_pos_right _ hb
  rw [e]
  exact add_pos_of_pos_of_nonneg (mul_pos ha hBT) (mul_nonneg ht hAB.le)

/-- Above the Y-ray, an upper point lies beyond the line YZ. -/
theorem beyond_above {h c : ℝ} {Y Z R : Point}
    (hh : 0 < h) (hc : 0 < c) (hy : 0 < Y.1) (hr : 0 ≤ R.1)
    (hYC : sarea (0,h) (c,0) Y < 0) (hRC : 0 < sarea (0,h) (c,0) R)
    (hYZ : 0 < sarea O Y Z) (hHZ : sarea (0,h) Y Z < 0)
    (hRay : 0 < sarea O Y R) : sarea Y Z R < 0 := by
  let K := h*Y.1-h*R.1-sarea O Y R
  have e : c*K = -Y.1*sarea (0,h) (c,0) R + R.1*sarea (0,h) (c,0) Y := by
    dsimp [K]
    simp only [sarea]
    ring
  have hk : K < 0 := by
    apply neg_of_mul_neg_right _ hc.le
    rw [e]
    nlinarith only [mul_pos hy hRC, mul_nonpos_of_nonneg_of_nonpos hr hYC.le]
  have hHZ' : sarea Y Z (0,h) < 0 := by rwa [sarea_cycle (0,h) Y Z]
  have hYZ' : 0 < sarea Y Z O := by rwa [sarea_cycle O Y Z]
  have ee : (h*Y.1)*sarea Y Z R =
      sarea O Y R * sarea Y Z (0,h) + K*sarea Y Z O := by
    dsimp [K]
    simp only [sarea]
    ring
  apply neg_of_mul_neg_right _ (mul_nonneg hh.le hy.le)
  rw [ee]
  exact add_neg (mul_neg_of_pos_of_neg hRay hHZ') (mul_neg_of_neg_of_pos hk hYZ')

/-- Below the Y-ray, an upper point lies beyond the line YX. -/
theorem beyond_below {h c : ℝ} {X Y R : Point}
    (hh : 0 < h) (hc : 0 < c) (hy : 0 < Y.2) (hr : 0 ≤ R.2)
    (hYC : sarea (0,h) (c,0) Y < 0) (hRC : 0 < sarea (0,h) (c,0) R)
    (hYX : sarea O Y X < 0) (hCX : 0 < sarea (c,0) Y X)
    (hRay : sarea O Y R < 0) : 0 < sarea Y X R := by
  have h₁ : sarea (0,c) (h,0) (transpose Y) < 0 := by
    simp only [sarea,transpose] at *
    linarith only [hYC]
  have h₂ : 0 < sarea (0,c) (h,0) (transpose R) := by
    simp only [sarea,transpose] at *
    linarith only [hRC]
  have h₃ : 0 < sarea O (transpose Y) (transpose X) := by
    simp only [sarea,transpose] at *
    linarith only [hYX]
  have h₄ : sarea (0,c) (transpose Y) (transpose X) < 0 := by
    simp only [sarea,transpose] at *
    linarith only [hCX]
  have h₅ : 0 < sarea O (transpose Y) (transpose R) := by
    simp only [sarea,transpose] at *
    linarith only [hRay]
  have h := beyond_above hc hh hy hr h₁ h₂ h₃ h₄ h₅
  simp only [sarea,transpose] at h ⊢
  linarith only [h]

/-- A lower point on the steeper side of the upper ray lies inside ORH. -/
theorem in_upper_ray_left (hA : C1Anchors h c d f) (hL : InTriangle L O C H)
    (hR : R ∈ unitSquare) (hHC : 0 < sarea H C R) (hRay : sarea O L R < 0) :
    InTriangle L H O R := by
  obtain ⟨hp,-⟩ := lower_upper_signs hA hL hR hHC
  refine ⟨hL.2.2, ?_, ?_⟩
  · rw [sarea_swap₂₃ O L R, neg_pos]
    exact hRay
  · rwa [sarea_cycle R H L] at hp

/-- A lower point on the shallower side of the upper ray lies inside OCR. -/
theorem in_upper_ray_right (hA : C1Anchors h c d f) (hL : InTriangle L O C H)
    (hR : R ∈ unitSquare) (hHC : 0 < sarea H C R) (hRay : 0 < sarea O L R) :
    InTriangle L O C R := by
  obtain ⟨-,hn⟩ := lower_upper_signs hA hL hR hHC
  exact ⟨hL.1, by rw [sarea_swap₂₃ C L R,neg_pos]; exact hn,
    by rwa [← sarea_cycle R O L]⟩

/-- Two rays through points above HC contain a point below HC that is between them. -/
theorem between_inside {h c : ℝ} {P Q L : Point} (hO : sarea (0,h) (c,0) O < 0)
    (hp : 0 < sarea (0,h) (c,0) P) (hq : 0 < sarea (0,h) (c,0) Q)
    (hl : sarea (0,h) (c,0) L < 0) (ho : 0 < sarea O P Q)
    (hr₁ : 0 < sarea O P L) (hr₂ : 0 < sarea O L Q) : InTriangle L O P Q := by
  let u := sarea O L Q
  let v := sarea O P L
  let k := sarea O P Q
  have e : k*sarea (0,h) (c,0) L =
      u*sarea (0,h) (c,0) P + v*sarea (0,h) (c,0) Q + (k-u-v)*sarea (0,h) (c,0) O := by
    dsimp [u,v,k]
    simp only [sarea]
    ring
  have hK : 0 < k-u-v := by
    by_contra! hn
    linarith only [e,mul_neg_of_pos_of_neg ho hl,mul_pos hr₂ hp,mul_pos hr₁ hq,
      mul_nonneg_of_nonpos_of_nonpos hn hO.le]
  refine ⟨hr₁, ?_, ?_⟩
  · have e : sarea P Q L = k-u-v := by
      dsimp [u,v,k]
      simp only [sarea]
      ring
    rwa [e]
  · rwa [← sarea_cycle Q O L]

theorem Core.ray_order (S : Core h c d f X Y Z P Q) :
    0 < sarea O X Y ∧ 0 < sarea O Y Z :=
  S.lowerCore.ray_order


end

end Heilbronn.Ten.OneCorner.Pentagon
