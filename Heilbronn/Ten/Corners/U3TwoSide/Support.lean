module

public import Heilbronn.Ten.Corners.U3TwoSide.HalfSquare
public import Heilbronn.Ten.Corners.U3ThreeSide.ConditionalGeometry

/-!
# The supporting triangle for the two C-side points

The B support ray is BY. The other ray is chosen by minimizing the
top-right perspective coordinate of the two C-side points. The affine
map to the upper half-square reverses orientation and does not decrease
the minimum area.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.Corners.U3TwoSide

open U3 ThreeCorners U3ThreeSide Nine.OppositeCorners Nine.CornerFamilies

local notation "σ" => ((93 : ℝ) / 1000)
local notation "t" => ((93 : ℝ) / 2000)

/-- Containments supplied by the supporting half-square calculation. -/
structure CSupport (P : Fin 10 → Point) (x y r s : Fin 7) : Prop where
  r_side : r ∈ lowerC P y
  s_side : s ∈ lowerC P y
  distinct : r ≠ s
  x_inside : InTriangle (P (freeIndex x)) (P 2) (P 1) (P (freeIndex r))
  s_inside : InTriangle (P (freeIndex s)) (P 2) (P 1) (P (freeIndex r))
  s_y : InTriangle (P (freeIndex s)) (P 2) (P (freeIndex y)) (P (freeIndex r))
  s_x : InTriangle (P (freeIndex s)) (P 2) (P (freeIndex x)) (P (freeIndex r))
  r_height : lowerAreaFloor ≤ 1 - (P (freeIndex r)).2

private theorem triangle_reversing {a b c d e f : ℝ} (hd : a * d - b * c < 0) {P A B C : Point} :
    InTriangle (affineMap a b c d e f P) (affineMap a b c d e f A)
      (affineMap a b c d e f B) (affineMap a b c d e f C) ↔ InTriangle P B A C := by
  have test (U V : Point) : 0 < sarea (affineMap a b c d e f U) (affineMap a b c d e f V)
      (affineMap a b c d e f P) ↔ 0 < sarea V U P := by
    rw [sarea_affineMap, sarea_swap₁₂ U V P]
    constructor
    · intro h
      by_contra! k
      have hnon := mul_nonpos_of_nonpos_of_nonneg hd.le (neg_nonpos.mp k)
      linarith only [h, hnon]
    · intro h
      exact mul_pos_of_neg_of_neg hd (neg_pos.mp h)
  constructor
  · intro h
    exact ⟨(test A B).mp h.1, (test C A).mp h.2.2, (test B C).mp h.2.1⟩
  · intro h
    exact ⟨(test A B).mpr h.1, (test B C).mpr h.2.2, (test C A).mpr h.2.1⟩

private theorem support_of_minimum {P : Fin 10 → Point} {x y z r s : Fin 7}
    (F : FanGeometry P x y z) (hr : r ∈ lowerC P y) (hs : s ∈ lowerC P y) (hrs : r ≠ s)
    (hoff : 1 - (P (freeIndex y)).2 ≤ (P (freeIndex y)).1)
    (hmin : (1 - (P (freeIndex r)).1) / (1 - (P (freeIndex r)).2) ≤
      (1 - (P (freeIndex s)).1) / (1 - (P (freeIndex s)).2)) : CSupport P x y r s := by
  let Y := P (freeIndex y)
  let X := P (freeIndex x)
  let R := P (freeIndex r)
  let S := P (freeIndex s)
  let B := P 1
  let C := P 2
  let depth (W : Point) := 1 - W.2
  let u := Y.1 / depth Y
  let v := (1 - R.1) / depth R
  let w := affineMap 1 u 1 (-v) (-u) v
  have b : B = (0, 1) := F.anchorB
  have c : C = (1, 1) := F.anchorC
  have hY : 0 < depth Y := by
    have h := F.outerY.2.1
    rw [F.anchorC, F.anchorB] at h
    convert h using 1
    unfold depth Y sarea
    ring
  have hx : x ∈ upperPoints P := by simp [F.upper]
  have hy : y ∈ upperPoints P := by simp [F.upper]
  have hR : 0 < depth R := by
    have h := (show R.2 < R.1 from hr.1).trans_le (F.square (freeIndex r)).2.1
    unfold depth
    linarith only [h]
  have hS : 0 < depth S := by
    have h := (show S.2 < S.1 from hs.1).trans_le (F.square (freeIndex s)).2.1
    unfold depth
    linarith only [h]
  have u1 : 1 ≤ u := (one_le_div hY).mpr hoff
  have v0 : 0 ≤ v := div_nonneg (sub_nonneg.mpr (F.square (freeIndex r)).2.1) hR.le
  have v1 : v < 1 := by
    unfold v
    rw [div_lt_one hR]
    unfold depth
    linarith only [(show R.2 < R.1 from hr.1)]
  have hu : u * depth Y = Y.1 := div_mul_cancel₀ _ hY.ne'
  have hv : v * depth R = 1 - R.1 := div_mul_cancel₀ _ hR.ne'
  have hsum : 1 ≤ u + v := by linarith only [u1, v0]
  have hd : (1 : ℝ) * (-v) - u * 1 < 0 := by linarith only [hsum]
  have coef : |(1 : ℝ) * (-v) - u * 1| = u + v := by rw [abs_of_neg hd]; ring
  have ew (W : Point) : w W = (W.1 - u * depth W, W.1 + v * depth W) := by
    unfold w depth affineMap
    ext <;> simp <;> ring
  have eB : w B = (0, 0) := by rw [ew, b]; simp [depth]
  have eC : w C = (1, 1) := by rw [ew, c]; simp [depth]
  let h := Y.1 + v * depth Y
  let f := R.1 - u * depth R
  have eY : w Y = (0, h) := by rw [ew, hu, sub_self]
  have eR : w R = (f, 1) := by rw [ew, hv]; ext <;> simp [f]
  have left {W : Point} (H : 0 < sarea B Y W) : 0 < W.1 - u * depth W := by
    rw [b] at H
    have e : depth Y * (W.1 - u * depth W) = sarea (0, 1) Y W := by
      calc
        _ = depth Y * W.1 - (u * depth Y) * depth W := by ring
        _ = _ := by rw [hu]; unfold depth sarea; ring
    by_contra! hnot
    linarith only [e, H, mul_nonpos_of_nonneg_of_nonpos hY.le hnot]
  have rightUpper {W : Point} (H : W.1 < W.2) (hw : W ∈ unitSquare) : W.1 + v * depth W < 1 := by
    have e := mul_le_mul_of_nonneg_right v1.le (sub_nonneg.mpr hw.2.2.2)
    unfold depth
    linarith only [e, H]
  have th : 0 < h := by
    unfold h
    have ht := mul_nonneg v0 hY.le
    have ht' := mul_le_mul_of_nonneg_right u1 hY.le
    linarith only [ht, hu, ht', hY]
  have hf : 0 < f := left hr.2
  have hf1 : f < 1 := by
    unfold f
    linarith only [(F.square (freeIndex r)).2.1, mul_pos (lt_of_lt_of_le zero_lt_one u1) hR]
  have th1 : h < 1 := rightUpper hy (F.square _)
  have support {W : Point} (hy : W.2 ≤ 1) (hl : 0 ≤ W.1 - u * depth W)
      (hr : W.1 + v * depth W ≤ 1) : w W ∈ halfSquare := by
    rw [ew]
    change 0 ≤ W.1 - u * depth W ∧ W.1 - u * depth W ≤ W.1 + v * depth W ∧
      W.1 + v * depth W ≤ 1
    have hn : 0 ≤ depth W := sub_nonneg.mpr hy
    refine ⟨hl, ?_, hr⟩
    linarith only [mul_nonneg v0 hn, mul_nonneg (show 0 ≤ u by linarith only [u1]) hn]
  have hXm := support (F.square (freeIndex x)).2.2.2 (left F.innerX.2.1).le
    (rightUpper hx (F.square (freeIndex x))).le
  have hSm := support (F.square (freeIndex s)).2.2.2 (left hs.2).le (by
    change v ≤ (1 - S.1) / depth S at hmin
    have ht := (le_div_iff₀ hS).mp hmin
    linarith only [ht])
  have hXinside : InTriangle (w X) (0, 0) (1, 1) (0, h) := by
    rw [← eB, ← eC, ← eY]
    exact (triangle_reversing hd).mpr F.innerX
  have hSout : ¬ InTriangle (w S) (0, 0) (1, 1) (0, h) := by
    rw [← eB, ← eC, ← eY]
    intro g
    have hg := ((triangle_reversing hd).mp g).2.2
    change 0 < sarea Y C S at hg
    have hp : 0 < sarea S C Y := by
      rw [c]
      exact upper_right_vertex hy hs.1
        ((show Y.1 < Y.2 from hy).trans_le (F.square (freeIndex y)).2.2.2)
        (F.square (freeIndex s)).2.1
    rw [sarea_swap₁₃ S C Y] at hg
    linarith only [hg, hp]
  have nrx := upper_lower_ne hr.1 hx
  have nry := upper_lower_ne hr.1 hy
  have nsx := upper_lower_ne hs.1 hx
  have nsy := upper_lower_ne hs.1 hy
  let g : Fin 6 → Fin 10 := ![1, 2, freeIndex y, freeIndex r, freeIndex s, freeIndex x]
  let D : Fin 6 → Point := P ∘ g
  have hg : Function.Injective g := by
    rw [← List.nodup_ofFn]
    simp [g, List.ofFn_succ, free_injective.eq_iff, (free_anchors _).2.1, (free_anchors _).2.2,
      nry.symm, nsy.symm, F.xy.symm, hrs, nrx, nsx]
  have hmD : t ≤ minTriangleArea D := min_sub F.floor D g (by decide) hg (fun _ => rfl)
  have hm : t ≤ minTriangleArea (halfSquareConfig h f (w S) (w X)) := by
    have ee : halfSquareConfig h f (w S) (w X) = w ∘ D := by
      funext i
      fin_cases i
      exacts [eB.symm, eC.symm, eY.symm, eR.symm, rfl, rfl]
    rw [ee]
    unfold w
    rw [minTriangleArea_affineMap, coef]
    have hh := mul_le_mul hsum hmD (by norm_num : 0 ≤ t) (by linarith only [hsum])
    linarith only [hh]
  have hmS : t ≤ minTriangleArea (anchorConfig h f (w S)) := hm.trans (min_anchor_le h f (w S) (w X)).1
  have hmX : t ≤ minTriangleArea (anchorConfig h f (w X)) := hm.trans (min_anchor_le h f (w S) (w X)).2
  have SIII : CellIII h f (w S) := by
    rcases Endpoint.three_cells_cover th th1 hf hf1 hSm hmS with hc | hc | hc
    · exact (hSout (Endpoint.in_AEH th th1 hf hf1 hSm hmS hc.2.1)).elim
    · exact (hSout (Endpoint.in_AEH th th1 hf hf1 hSm hmS hc.2.1)).elim
    · exact hc
  have XII : CellII h f (w X) := by
    rcases Endpoint.three_cells_cover th th1 hf hf1 hXm hmX with hx | hx | hx
    · exact (Endpoint.not_I_III th th1 hf hf1 hXm hSm hmX hmS hx SIII).elim
    · exact hx
    · exact (lt_asymm hXinside.2.1 hx.2.1).elim
  have XR : InTriangle X C B R := by
    have hX := Endpoint.in_AEF th th1 hf hf1 hXm hmX XII.1
    rw [← eB, ← eC, ← eR] at hX
    exact (triangle_reversing hd).mp hX
  have SR : InTriangle S C B R := by
    have hS := Endpoint.in_AEF th th1 hf hf1 hSm hmS SIII.1
    rw [← eB, ← eC, ← eR] at hS
    exact (triangle_reversing hd).mp hS
  have SYR : InTriangle S C Y R := by
    have hS := inTri_EFH th th1 hf hf1 (by norm_num : 0 < σ) hSm (by linarith only [hmS])
      SIII.2.1 SIII.2.2
    rw [← eC, ← eR, ← eY] at hS
    exact inTri_rot ((triangle_reversing hd).mp hS)
  have SXR : InTriangle S C X R := by
    have hS := cell_III_inside_EFX th th1 hf hf1 hSm hXm hm SIII XII
    rw [← eC, ← eR] at hS
    exact inTri_rot ((triangle_reversing hd).mp hS)
  have hminsub : t ≤ minTriangleArea ![C, B, R, X, S] :=
    min_sub hmD _ ![1, 0, 3, 5, 4] (by decide) (by decide)
      (fun i => by fin_cases i <;> rfl)
  have hb := two_ccw (by norm_num) XR SR hminsub
  rw [c, b, show sarea (1, 1) (0, 1) R = 1 - R.2 by unfold sarea; ring] at hb
  exact ⟨hr, hs, hrs, XR, SR, SYR, SXR, by unfold lowerAreaFloor; linarith only [hb]⟩

/-- Two C-side labels, ordered by the right support ray. -/
theorem exists_c_support {P : Fin 10 → Point} {x y z : Fin 7} (F : FanGeometry P x y z)
    (hoff : 1 - (P (freeIndex y)).2 ≤ (P (freeIndex y)).1)
    (hC : (lowerC P y).ncard = 2) : ∃ r s : Fin 7, CSupport P x y r s := by
  obtain ⟨a, b, hab, he⟩ := Set.ncard_eq_two.mp hC
  have ha : a ∈ lowerC P y := by simp [he]
  have hb : b ∈ lowerC P y := by simp [he]
  rcases le_total ((1 - (P (freeIndex a)).1) / (1 - (P (freeIndex a)).2))
      ((1 - (P (freeIndex b)).1) / (1 - (P (freeIndex b)).2)) with h | h
  · exact ⟨a, b, support_of_minimum F ha hb hab hoff h⟩
  · exact ⟨b, a, support_of_minimum F hb ha hab.symm hoff h⟩

end Heilbronn.Ten.Corners.U3TwoSide
