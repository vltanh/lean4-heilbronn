module

public import Heilbronn.Ten.OneCorner.Pentagon.Box
public import Heilbronn.Ten.OneCorner.Pentagon.EndpointBounds

/-! Fixed cross signs and the five upper bounds on the small actual triangles. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.Pentagon

open Nine.CornerFamilies (mesh_ccw)
open Nine.QuadrilateralHull (InQuad)

local notation "s" => (93 / 1000 : ℝ)

section
variable {h c d f : ℝ} {X Y Z P Q R L : Point}

local notation "V" => config h c d f ![X,Y,Z,P,Q]
local notation "g" => coordinates h c d f X Y Z P Q
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

/-- A lower point and an upper point lie on the opposite sides of the chord HC. -/
theorem lower_upper_signs (hA : C1Anchors h c d f)
    (hL : InTriangle L O C H) (hR : R ∈ unitSquare) (hHC : 0 < sarea H C R) :
    0 < sarea H L R ∧ sarea C L R < 0 := by
  have hh : 0 < h := hA.1.trans_le hA.2.1
  have hc : 0 < c := hA.2.2.2.1.trans_le hA.2.2.2.2.1
  have hLR : sarea H C L < 0 := by
    rw [sarea_swap₁₂ C H L, neg_lt_zero]
    exact hL.2.1
  have hx : 0 < L.1 := by
    have hL' : 0 < sarea H O L := hL.2.2
    apply pos_of_mul_pos_right _ hh.le
    simpa [sarea] using hL'
  have hy : 0 < L.2 := by
    have hL' : 0 < sarea O C L := hL.1
    apply pos_of_mul_pos_right _ hc.le
    simpa [sarea] using hL'
  have eH : c * sarea H L R = L.1 * sarea H C R - R.1 * sarea H C L := by
    simp only [sarea]
    ring
  have eC : h * sarea C L R = R.2 * sarea H C L - L.2 * sarea H C R := by
    simp only [sarea]
    ring
  constructor
  · apply pos_of_mul_pos_right _ hc.le
    rw [eH]
    linarith only [mul_pos hx hHC, mul_nonpos_of_nonneg_of_nonpos hR.1 hLR.le]
  · apply neg_of_mul_neg_right _ hh.le
    rw [eC]
    linarith only [mul_pos hy hHC, mul_nonpos_of_nonneg_of_nonpos hR.2.2.1 hLR.le]

theorem LowerCore.lower_upper_zx (W : LowerCore h c d f X Y Z P Q) (hg : Box g)
    (hR : R ∈ unitSquare) (hHC : 0 < sarea H C R) :
    0 < sarea Z X R ∧ sarea Z X R ≤ 1-2*s-15*s*s := by
  have ha := W.anchors
  have hh := ha.1.trans_le ha.2.1
  have hc := ha.2.2.2.1.trans_le ha.2.2.2.2.1
  have hp : 0 < sarea H O C := by simpa [sarea] using mul_pos hh hc
  have ⟨_,_,_,_,hOXZ,_,_,hHZX,_,_,_,_,hCZX⟩ := mesh_ccw hp W.lower_mesh
  have hz_hi : Z.1 ≤ 27/100 := by simpa [high,coordinates] using (hg 6).2
  have hx_lo : 149/500 ≤ X.1 := by simpa [low,coordinates] using (hg 8).1
  have ha_hi : X.2 ≤ 27/100 := by simpa [high,coordinates] using (hg 9).2
  have hw_lo : 279/1000 ≤ Z.2 := by simpa [low,coordinates] using (hg 7).1
  let A := X.1-Z.1
  let B := Z.2-X.2
  let K := X.1*Z.2-Z.1*X.2
  have hA : 0 < A := by dsimp [A]; linarith only [hz_hi,hx_lo]
  have hB : 0 < B := by dsimp [B]; linarith only [ha_hi,hw_lo]
  have hK : 0 < K := by simpa [K,sarea,mul_comm Z.1 X.2] using hOXZ
  have ez : ∀ T : Point, sarea Z X T = A*T.2+B*T.1-K := by
    intro T
    dsimp [A,B,K,sarea]
    ring
  have hH : K < h*A := by
    have e : 0 < sarea Z X H := by rwa [sarea_cycle H Z X]
    rw [ez] at e
    dsimp only at e
    linarith only [e]
  have hC : K < c*B := by
    have e : 0 < sarea Z X C := by rwa [sarea_cycle C Z X]
    rw [ez] at e
    dsimp only at e
    linarith only [e]
  constructor
  · have e : (c*h)*sarea Z X R =
        (c*R.2)*(h*A-K) + (h*R.1)*(c*B-K) + K*sarea H C R := by
      rw [ez]
      simp only [sarea]
      ring
    apply pos_of_mul_pos_right _ (mul_nonneg hc.le hh.le)
    rw [e]
    exact add_pos_of_nonneg_of_pos
      (add_nonneg (mul_nonneg (mul_nonneg hc.le hR.2.2.1) (sub_nonneg.mpr hH.le))
        (mul_nonneg (mul_nonneg hh.le hR.1) (sub_nonneg.mpr hC.le)))
      (mul_pos hK hHC)
  · let U : ℝ := 1-4*s
    have hx : X.1 ≤ U := by
      have h := (hg 8).2
      norm_num [high,coordinates,U] at h ⊢
      exact h
    have hw : Z.2 ≤ U := by
      have h := (hg 7).2
      norm_num [high,coordinates,U] at h ⊢
      exact h
    have hz : s ≤ Z.1 := (W.free_coords 2).1
    have hs : s ≤ X.2 := (W.free_coords 0).2.2.1
    have hX := W.square 5
    have hZ := W.square 7
    have hX₂ : X.2 ≤ 1 := hX.2.2.2
    have hZ₂ : Z.2 ≤ 1 := hZ.2.2.2
    have h₁ : X.1+Z.2-X.1*Z.2 ≤ 2*U-U^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hZ₂),
        mul_nonneg (sub_nonneg.mpr hw) (by norm_num [U] : 0 ≤ 1-U)]
    have h₂ : 2*s-s^2 ≤ Z.1+X.2-Z.1*X.2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hX₂),
        mul_nonneg (sub_nonneg.mpr hs) (by norm_num : 0 ≤ 1-s)]
    rw [ez]
    have hs₁ := mul_nonneg hA.le (sub_nonneg.mpr hR.2.2.2)
    have hs₂ := mul_nonneg hB.le (sub_nonneg.mpr hR.2.1)
    dsimp [U] at h₁
    dsimp [A,B,K] at hs₁ hs₂ ⊢
    nlinarith only [h₁,h₂,hs₁,hs₂]

private theorem side_fan_bound {c d u v : ℝ} (hc₀ : 3*s ≤ c) (hc₁ : c ≤ 1)
    (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1-s) (hu : 3*s ≤ u) (hv : v ≤ 1-4*s) :
    d*(c-u)+(1-c)*v ≤ 1-4*s+3*s*s := by
  have h₁ := mul_nonneg hd₀ (sub_nonneg.mpr hu)
  have h₂ := mul_nonneg (sub_nonneg.mpr hd₁) (sub_nonneg.mpr hc₀)
  have h₃ := mul_nonneg (sub_nonneg.mpr hc₁) (sub_nonneg.mpr hv)
  nlinarith only [h₁,h₂,h₃,hc₁]

theorem LowerCore.y_fan_bounds (W : LowerCore h c d f X Y Z P Q) (hg : Box g) :
    sarea C D Y ≤ 1-4*s+3*s*s ∧ -sarea H F Y ≤ 1-4*s+3*s*s ∧
      sarea D F Y ≤ 1-4*s+s*s := by
  have hh := W.anchors.2.2.1.le
  have hc := W.anchors.2.2.2.2.2.le
  have hCh := W.anchors.1.trans_le W.anchors.2.1
  have hCc := W.anchors.2.2.2.1.trans_le W.anchors.2.2.2.2.1
  obtain ⟨hd₀,hf₀,hd₁,hf₁⟩ := exterior_anchor_bounds W.anchors W.clearance
  obtain ⟨hu,hv,-⟩ := W.axis_mesh
  have hY : Y ∈ unitSquare := W.square 6
  have hU : 3*s ≤ Y.1 := by nlinarith only [hu,mul_nonneg (sub_nonneg.mpr hh) hY.1]
  have hV : 3*s ≤ Y.2 := by nlinarith only [hv,mul_nonneg (sub_nonneg.mpr hc) hY.2.2.1]
  have hUu : Y.1 ≤ 1-4*s := by
    have he := (hg 4).2
    norm_num [high,coordinates] at he ⊢
    exact he
  have hVu : Y.2 ≤ 1-4*s := by
    have he := (hg 5).2
    norm_num [high,coordinates] at he ⊢
    linarith only [he]
  have hc₀ : 3*s ≤ c := by nlinarith only [hv,mul_nonneg hCc.le (sub_nonneg.mpr hY.2.2.2)]
  have hh₀ : 3*s ≤ h := by nlinarith only [hu,mul_nonneg hCh.le (sub_nonneg.mpr hY.2.1)]
  refine ⟨?_,?_,?_⟩
  · have h := side_fan_bound hc₀ hc W.anchors.1.le hd₁ hU hVu
    simp only [sarea]
    linarith only [h]
  · have h := side_fan_bound hh₀ hh W.anchors.2.2.2.1.le hf₁ hV hUu
    simp only [sarea]
    linarith only [h]
  · have h₁ := mul_nonneg (sub_nonneg.mpr (hd₁.trans (by norm_num : 1-s ≤ 1))) (sub_nonneg.mpr hU)
    have h₂ := mul_nonneg (sub_nonneg.mpr (hf₁.trans (by norm_num : 1-s ≤ 1))) (sub_nonneg.mpr hV)
    have e : sarea D F Y ≤ 1-d*f-3*s*(2-d-f) := by
      simp only [sarea]
      nlinarith only [h₁,h₂]
    apply e.trans
    rcases le_or_gt f (3*s) with hf | hf
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hd₁) (sub_nonneg.mpr hf),hf₀]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hd₀) (sub_nonneg.mpr hf.le),hf₁]

theorem LowerCore.fixed_ray_signs (W : LowerCore h c d f X Y Z P Q) (hg : Box g) (huv : Y.2 ≤ Y.1) :
    0 < sarea O D Z ∧ sarea O F X < 0 ∧ sarea O F Y < 0 := by
  have hz : Z.1 ≤ 27/100 := by simpa [high,coordinates] using (hg 6).2
  have hw : 279/1000 ≤ Z.2 := by simpa [low,coordinates] using (hg 7).1
  have hx : 149/500 ≤ X.1 := by simpa [low,coordinates] using (hg 8).1
  have ha : X.2 ≤ 27/100 := by simpa [high,coordinates] using (hg 9).2
  have hd : d ≤ 907/1000 := by simpa [high,coordinates] using (hg 2).2
  have hf : f ≤ 907/1000 := by simpa [high,coordinates] using (hg 3).2
  have hy : 279/1000 ≤ Y.2 := by simpa [low,coordinates] using (hg 5).1
  have hd₀ := W.anchors.1.le
  have hf₀ := W.anchors.2.2.2.1.le
  have hf₁ := W.anchors.2.2.2.2.1.trans_lt W.anchors.2.2.2.2.2
  refine ⟨?_,?_,?_⟩ <;> simp [sarea]
  · nlinarith only [mul_nonneg hd₀ (sub_nonneg.mpr hz), hd, hw]
  · nlinarith only [mul_nonneg hf₀ (sub_nonneg.mpr ha), hf, hx]
  · nlinarith only [mul_pos (sub_pos.mpr hf₁) (by linarith only [hy] : 0 < Y.2),huv]

theorem Core.lower_upper_zx (W : Core h c d f X Y Z P Q) (hg : Box g)
    (hR : R ∈ unitSquare) (hHC : 0 < sarea H C R) :
    0 < sarea Z X R ∧ sarea Z X R ≤ 1-2*s-15*s*s :=
  W.lowerCore.lower_upper_zx hg hR hHC

theorem Core.y_fan_bounds (W : Core h c d f X Y Z P Q) (hg : Box g) :
    sarea C D Y ≤ 1-4*s+3*s*s ∧ -sarea H F Y ≤ 1-4*s+3*s*s ∧
      sarea D F Y ≤ 1-4*s+s*s :=
  W.lowerCore.y_fan_bounds hg

theorem Core.fixed_ray_signs (W : Core h c d f X Y Z P Q) (hg : Box g) (huv : Y.2 ≤ Y.1) :
    0 < sarea O D Z ∧ sarea O F X < 0 ∧ sarea O F Y < 0 :=
  W.lowerCore.fixed_ray_signs hg huv


end

end Heilbronn.Ten.OneCorner.Pentagon
