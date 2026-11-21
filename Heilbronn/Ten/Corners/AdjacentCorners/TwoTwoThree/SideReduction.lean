module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree.RightHull
public import Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree.SideBounds

/-!
# Side hull reduction of the (2, 2, 3) row

The left hull is triangular and the right hull has two distinct support
contacts. The remaining right point lies strictly inside both triangles
on the prescribed base and one of the contacts.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoTwoThree

open Nine.TypeII

local notation "σ" => ((93 : ℝ) / 1000)
local notation "t" => ((93 : ℝ) / 2000)

/-- Physical doubled area of a right triangle with the prescribed base. -/
theorem right_area (b : ℝ) (W : Point) :
    sarea ptC (ptB b) W = W.1 - b - (1 - b) * W.2 := by unfold ptC ptB sarea; ring

/-- A support apex also lies in the square. -/
theorem RightSupport.square {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {h f x : Fin 3} {R : Point} (F : CaseData P b l p r) (H : RightSupport P b r h f x R) :
    R ∈ unitSquare := by
  obtain ⟨a, d, c, ha, hd, hc, hs, he⟩ := exists_bary_of_mem_convexHull H.apex
  rw [he]
  have hbd := mul_le_mul_of_nonneg_left F.bottom_half hd
  have hh := mul_nonneg hd F.bottom_pos.le
  unfold ptC ptB
  change 0 ≤ a * 1 + d * b + c * 1 ∧ a * 1 + d * b + c * 1 ≤ 1 ∧
    0 ≤ a * 1 + d * 0 + c * 0 ∧ a * 1 + d * 0 + c * 0 ≤ 1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [ha, hd, hc, hs, hh, hbd]

/-- The actual bottom contact does not exceed the support apex height. -/
theorem RightSupport.contact_height_le {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {h f x : Fin 3} {R : Point} (F : CaseData P b l p r) (H : RightSupport P b r h f x R) :
    (P (r h)).2 ≤ R.2 := by
  obtain ⟨a, c, ha, hc, has, he⟩ := H.frame.2.2.1
  have hR := (H.square F).2.2.1
  rw [← he]
  change a * 0 + c * R.2 ≤ R.2
  have hcc : c ≤ 1 := by linarith only [has, ha]
  linarith only [mul_le_mul_of_nonneg_right hcc hR]

/-- The five-point endpoint bound gives the physical support area floor. -/
theorem RightSupport.area_floor {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {h f x : Fin 3} {R : Point} (F : CaseData P b l p r) (H : RightSupport P b r h f x R) :
    σ ≤ kEnd * sarea ptC (ptB b) R := by
  have hm := right_min F H.hbne.symm H.fxne H.hxne
  have hpos := lt_of_lt_of_le (by norm_num : (0 : ℝ) < t) hm
  linarith only [hm, min_le_of_support H.frame hpos]

/-- The support area floor bounds the height of the actual bottom contact. -/
theorem RightSupport.contact_height {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {h f x : Fin 3} {R : Point} (F : CaseData P b l p r) (H : RightSupport P b r h f x R) :
    (P (r h)).2 ≤ 1 - σ / (kEnd * (1 - b)) := by
  apply (H.contact_height_le F).trans
  rw [le_sub_comm, div_le_iff₀ (mul_pos kEnd_pos (by linarith only [F.bottom_half]))]
  have h := H.area_floor F
  rw [right_area] at h
  have hr := mul_le_mul_of_nonneg_left (H.square F).2.1 kEnd_pos.le
  linarith only [h, hr]

private theorem left_x_le {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    (F : CaseData P b l p r) : (P p).1 ≤ b := by
  classical
  have h : sarea ptD (ptB b) (P p) < 0 := (Finset.mem_filter.mp F.left_label).2
  have e : sarea ptD (ptB b) (P p) = (P p).1 + b * (P p).2 - b := by unfold ptD ptB sarea; ring
  rw [e] at h
  linarith only [h, mul_nonneg F.bottom_pos.le (F.square p).2.2.1]

private theorem bridge_clearance {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    (F : CaseData P b l p r) (i : Fin 3) :
    σ ≤ b * (P (r i)).2 + l * ((P (r i)).1 - b) := by
  have hmin := two_le_abs (area_of_le_min F.floor 2 3 (r i) (by decide)
    (F.right_ne i).2.2.2.1.symm (F.right_ne i).2.2.1.symm)
  rw [F.e_eq, F.b_eq] at hmin
  have e : sarea (ptE l) (ptB b) (P (r i)) = b * (P (r i)).2 + l * ((P (r i)).1 - b) := by
    unfold ptE ptB sarea; ring
  rw [e, abs_of_nonneg (add_nonneg (mul_nonneg F.bottom_pos.le (F.square (r i)).2.2.1)
    (mul_nonneg F.left_pos.le (sub_nonneg.mpr (right_horizontal F i).le)))] at hmin
  linarith only [hmin]

private theorem left_quadrilateral_false {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    (F : CaseData P b l p r) (hb : 4 * σ ≤ b)
    (hp : (P p).2 ≤ 1 - 2 * Real.sqrt (σ / b)) : False := by
  rcases right_hull F with ⟨i, hi⟩ | ⟨h, f, x, R, H⟩
  · have h := hi.area_floor
    rw [right_area] at h
    have r0 := mul_nonneg (show 0 ≤ 1 - b by linarith only [F.bottom_half]) (F.square (r i)).2.2.1
    have sr : (173 / 100 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    unfold Ktwo at h
    linarith only [h, hb, r0, (F.square (r i)).2.1, sr]
  · let L := P p
    let Q := P (r h)
    have hArea := two_le_abs (area_of_le_min F.floor 3 (r h) p (F.right_ne h).2.2.2.1.symm
      (F.right_ne h).2.2.2.2 F.left_ne.2.2.2.symm)
    rw [F.b_eq] at hArea
    change 2 * t ≤ |sarea (ptB b) Q L| at hArea
    have e : sarea (ptB b) Q L = (b - L.1) * Q.2 + (Q.1 - b) * L.2 := by unfold ptB sarea; ring
    rw [e, abs_of_nonneg (add_nonneg
      (mul_nonneg (sub_nonneg.mpr (left_x_le F)) (F.square (r h)).2.2.1)
      (mul_nonneg (sub_nonneg.mpr (right_horizontal F h).le) (F.square p).2.2.1))] at hArea
    have h1 := mul_le_mul_of_nonneg_right (show b - L.1 ≤ b by linarith only [(F.square p).1])
      (F.square (r h)).2.2.1
    have h2 := mul_le_mul_of_nonneg_right
      (show Q.1 - b ≤ 1 - b by linarith only [(F.square (r h)).2.1]) (F.square p).2.2.1
    have h3 := mul_le_mul_of_nonneg_left (H.contact_height F) F.bottom_pos.le
    have h4 := mul_le_mul_of_nonneg_left hp (show 0 ≤ 1 - b by linarith only [F.bottom_half])
    have h5 := quartic_gap hb F.bottom_half
    rw [mul_sub, ← mul_div_assoc, mul_one] at h3
    linarith only [hArea, h1, h2, h3, h4, h5]

/-- Section 4 leaves only the triangular left hull. -/
theorem left_is_triangle {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    (F : CaseData P b l p r) : InTriangle (P p) ptD (ptE l) (ptB b) := by
  rcases left_hull F with h | ⟨hb, hy⟩
  · exact h
  · exact (left_quadrilateral_false F hb hy).elim

/-- Section 5 excludes a triangular right hull. -/
theorem exists_right_support {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    (F : CaseData P b l p r) : ∃ h f x R, RightSupport P b r h f x R := by
  rcases right_hull F with ⟨i, h⟩ | h
  · have hi := h.area_floor
    rw [right_area] at hi
    have ht := wide_bridge_lt F.bottom_pos F.bottom_half F.left_pos.le
      (left_triangle_floor F (left_is_triangle F)) (F.square (r i)) (F.square (r i))
      (right_horizontal F i).le le_rfl hi
    exact (not_lt_of_ge (bridge_clearance F i) ht).elim
  · exact h

/-- Section 6 leaves cell II in the right supporting triangle. -/
theorem right_cell_II {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {h f x : Fin 3} {R : Point} (F : CaseData P b l p r) (H : RightSupport P b r h f x R) :
    InTriangle (P (r x)) ptC (ptB b) (P (r h)) ∧
      InTriangle (P (r x)) ptC (ptB b) (P (r f)) := by
  let Ω := sarea ptC (ptB b) R
  let η := σ / Ω
  let X := P (r x)
  obtain ⟨a, d, c, k, e, g, h₀, f₀, hd, hC, hB, -, hF, hH, hN⟩ :=
    exists_affineMap_hsNormal H.frame
  let T := affineMap a d c k e g
  let Q : Fin 5 → Point := ![ptC, ptB b, P (r f), P (r h), X]
  have eq : T ∘ Q = hsConfig h₀ f₀ (T X) := by
    funext i
    fin_cases i
    exacts [hC, hB, hF, hH, rfl]
  have Ω0 : 0 < Ω := H.frame.1
  have η0 : 0 < η := div_pos (by norm_num) Ω0
  have hmin : η / 2 ≤ minTriangleArea (hsConfig h₀ f₀ (T X)) := by
    rw [← eq]
    unfold T
    rw [minTriangleArea_affineMap, hd, abs_of_pos (one_div_pos.mpr Ω0)]
    have hm : t ≤ minTriangleArea Q := right_min F H.hbne.symm H.fxne H.hxne
    have hp := mul_le_mul_of_nonneg_left hm (one_div_pos.mpr Ω0).le
    unfold η
    linarith only [hp, show σ / Ω / 2 = (1 / Ω) * t by ring]
  have hleft := left_triangle_floor F (left_is_triangle F)
  have hsmall : 1 / 10 < η := by
    unfold η
    rw [lt_div_iff₀ Ω0]
    have hb : 3 * σ ≤ b := by linarith only [hleft, mul_nonneg F.bottom_pos.le F.left_pos.le]
    have hc : Ω ≤ 1 - b := H.area_cap
    linarith only [hb, hc]
  have forbid (hn : η ≤ 1 / Ktwo) : False := by
    dsimp only [η] at hn
    rw [div_le_div_iff₀ Ω0 Ktwo_pos] at hn
    rw [one_mul] at hn
    change σ * Ktwo ≤ sarea ptC (ptB b) R at hn
    rw [right_area] at hn
    have hh := wide_bridge_lt F.bottom_pos F.bottom_half F.left_pos.le hleft
      (H.square F) (F.square (r h)) (right_horizontal F h).le (H.contact_height_le F) (by linarith only [hn])
    exact (not_lt_of_ge (bridge_clearance F h) hh)
  obtain ⟨cases, -, inII, -, -, -⟩ := hsNormal_five_cells hN η0 hmin
  have hII : InCellII hsA hsE (hsH h₀) (hsF f₀) (T X) := by
    rcases cases with h | h | h | h | h
    · exact (forbid (inCellI_bound hN η0 hmin h).2).elim
    · exact h
    · exact (forbid (inCellIII_bound hN η0 hmin h).2).elim
    · linarith only [inCellIV_bound hN η0 hmin h, hsmall]
    · have hh := inCellV_bound hN η0 hmin h
      linarith only [hh.2.1, hh.2.2, hsmall]
  have inverse {U V W : Point} (h : InTriangle (T X) (T U) (T V) (T W)) :
      InTriangle X U V W := by
    obtain ⟨ha, hb, hc⟩ := h
    unfold T at ha hb hc
    rw [sarea_affineMap, hd] at ha hb hc
    have pos : 0 < 1 / Ω := one_div_pos.mpr Ω0
    exact ⟨Nine.CornerFamilies.pos_of_mul_pos_right' (by simpa only [mul_comm] using ha) pos,
      Nine.CornerFamilies.pos_of_mul_pos_right' (by simpa only [mul_comm] using hb) pos,
      Nine.CornerFamilies.pos_of_mul_pos_right' (by simpa only [mul_comm] using hc) pos⟩
  obtain ⟨hfirst, hsecond⟩ := inII hII
  rw [← hC, ← hB, ← hH] at hfirst
  rw [← hC, ← hB, ← hF] at hsecond
  exact ⟨inverse hfirst, inverse hsecond⟩

end Heilbronn.Ten.AdjacentCorners.TwoTwoThree
