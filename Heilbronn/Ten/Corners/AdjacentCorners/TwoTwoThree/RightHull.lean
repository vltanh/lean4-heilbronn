module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree.Setup

/-!
# The right hull and its support triangle
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoTwoThree

open Nine.TypeII

local notation "σ" => ((93 : ℝ) / 1000)
local notation "t" => ((93 : ℝ) / 2000)

/-- The three chosen right labels always form a five-point subconfiguration
with the distinct base vertices C and B. -/
theorem right_min {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    (F : CaseData P b l p r) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    t ≤ minTriangleArea ![ptC, ptB b, P (r i), P (r j), P (r k)] := by
  let f : Fin 5 → Fin 10 := ![1, 3, r i, r j, r k]
  have hf : Function.Injective f := by
    rw [← List.nodup_ofFn]
    simp [f, List.ofFn_succ, (F.right_ne _).2.1.symm, (F.right_ne _).2.2.2.1.symm,
      F.right_inj.eq_iff, hij, hik, hjk]
  apply min_sub F.floor _ f (by decide) hf
  intro a
  fin_cases a
  · exact F.c_eq.symm
  · exact F.b_eq.symm
  all_goals rfl

/-- The actual right labels are strictly on the right side of BC. -/
theorem right_ray_pos {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    (F : CaseData P b l p r) (i : Fin 3) : 0 < sarea ptC (ptB b) (P (r i)) := by
  classical
  have h : sarea (ptB b) ptC (P (r i)) < 0 := (Finset.mem_filter.mp (F.right_labels i)).2
  rw [sarea_swap₁₂ (ptB b) ptC]
  exact neg_pos.mpr h

/-- Any right point has horizontal coordinate strictly beyond B. -/
theorem right_horizontal {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    (F : CaseData P b l p r) (i : Fin 3) : b < (P (r i)).1 := by
  have h := right_ray_pos F i
  have hnon := mul_nonneg (show 0 ≤ 1 - b by linarith only [F.bottom_half]) (F.square (r i)).2.2.1
  have e : sarea ptC (ptB b) (P (r i)) = (P (r i)).1 - b - (1 - b) * (P (r i)).2 := by
    unfold ptC ptB sarea
    ring
  linarith only [h, e, hnon]

/-- The triangular right alternative gives one actual apex. -/
structure RightTriangle (P : Fin 10 → Point) (b : ℝ) (r : Fin 3 → Fin 10) (i : Fin 3) : Prop where
  interior : ∀ j : Fin 3, j ≠ i → InTriangle (P (r j)) ptC (ptB b) (P (r i))
  area_floor : Ktwo * σ ≤ sarea ptC (ptB b) (P (r i))

/-- Right support of the three actual labels, with the bottom contact first. -/
structure RightSupport (P : Fin 10 → Point) (b : ℝ) (r : Fin 3 → Fin 10)
    (h f x : Fin 3) (R : Point) : Prop where
  hbne : h ≠ f
  hxne : h ≠ x
  fxne : f ≠ x
  apex : R ∈ convexHull ℝ ({ptC, ptB b, (1, 0)} : Set Point)
  frame : IsSupportTriangle ptC (ptB b) R (P (r f)) (P (r h)) (P (r x))
  area_cap : sarea ptC (ptB b) R ≤ 1 - b

/-- Either the two extreme rays contact one actual apex or they reach
distinct contacts on the sides of an auxiliary triangle. -/
theorem right_hull {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    (F : CaseData P b l p r) :
    (∃ i, RightTriangle P b r i) ∨ ∃ h f x R, RightSupport P b r h f x R := by
  classical
  let V (i : Fin 3) := P (r i)
  let U := ptC
  let B := ptB b
  let W : Point := (1, 0)
  have hb1 : b < 1 := by linarith only [F.bottom_half]
  have Δ : sarea U B W = 1 - b := by unfold U B W ptC ptB sarea; ring
  have hΔ : 0 < sarea U B W := by rw [Δ]; linarith only [hb1]
  have pm (i : Fin 3) : V i ∈ convexHull ℝ ({U, B, W} : Set Point) :=
    right_mem_TR hb1 (F.square (r i)) (Finset.mem_filter.mp (F.right_labels i)).2
  have hpos (i : Fin 3) : 0 < sarea U B (V i) := right_ray_pos F i
  have h0 := lt_of_lt_of_le (by norm_num : (0 : ℝ) < t) F.floor
  have nU (i j : Fin 3) (ne : i ≠ j) : sarea U (V i) (V j) ≠ 0 := by
    unfold U V
    rw [← F.c_eq]
    exact sarea_ne_zero_of_min_pos h0 1 (r i) (r j) (F.right_ne i).2.1.symm
      (F.right_inj.ne ne) (F.right_ne j).2.1.symm
  have nB (i j : Fin 3) (ne : i ≠ j) : sarea B (V i) (V j) ≠ 0 := by
    unfold B V
    rw [← F.b_eq]
    exact sarea_ne_zero_of_min_pos h0 3 (r i) (r j) (F.right_ne i).2.2.2.1.symm
      (F.right_inj.ne ne) (F.right_ne j).2.2.2.1.symm
  obtain ⟨f, hf⟩ := exists_extreme_left U B V hpos nU
  obtain ⟨h, hh⟩ := exists_extreme_right U B V hpos nB
  by_cases he : h = f
  · rw [he] at hh
    have hin (i : Fin 3) (hi : i ≠ f) : InTriangle (V i) U B (V f) :=
      inTriangle_of_extreme (hpos i) (hf i hi) (hh i hi)
    have choose_two : ∀ i : Fin 3, ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide
    obtain ⟨j, k, hfj, hfk, hjk⟩ := choose_two f
    have hfloor := two_ccw (by norm_num) (hin j hfj.symm) (hin k hfk.symm)
      (right_min F hfj hfk hjk)
    exact Or.inl ⟨f, hin, by unfold Ktwo; linarith only [hfloor]⟩
  · have choose_other : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by decide
    obtain ⟨x, hx, fx⟩ := choose_other h f he
    obtain ⟨_, wp, -, -⟩ := sarea_nonneg_of_mem_convexHull hΔ.le (pm f)
    obtain ⟨vq, -, -, -⟩ := sarea_nonneg_of_mem_convexHull hΔ.le (pm h)
    obtain ⟨R, hR, hcap, hF, hH, hinside, hAP⟩ :=
      support_apex hΔ (hpos f) wp (hpos h) vq (hf h he) (hh f (Ne.symm he))
    have hX := hinside (V x) (hpos x).le (hf x fx.symm).le (hh x hx.symm).le
    exact Or.inr ⟨h, f, x, R, he, hx, fx, hAP, ⟨hR, hF, hH, hX⟩, Δ ▸ hcap⟩

end Heilbronn.Ten.AdjacentCorners.TwoTwoThree
