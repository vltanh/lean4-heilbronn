module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree.RowCoverage

/-!
# The placement theorem for the eight-point core
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoTwoThree

open Nine.TypeII Nine.CornerFamilies

local notation "σ" => ((93 : ℝ) / 1000)

private theorem dhx_positive {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {j k x : Fin 3} {R : Point} (F : CaseData P b l p r) (S : RightSupport P b r j k x R) :
    0 < sarea ptD (P (r j)) (P (r x)) := by
  have nH := core_ne F S 3 6 7 (by decide) (by decide) (by decide)
  have nK := core_ne F S 4 6 7 (by decide) (by decide) (by decide)
  have nD := core_ne F S 0 3 7 (by decide) (by decide) (by decide)
  change sarea (P (r j)) (P p) (P (r x)) ≠ 0 at nH
  change sarea (P (r k)) (P p) (P (r x)) ≠ 0 at nK
  change sarea ptD (P (r j)) (P (r x)) ≠ 0 at nD
  rcases nH.lt_or_gt with hH | hH
  · rcases nD.lt_or_gt with hD | hD
    · rcases nK.lt_or_gt with hK | hK
      · exfalso
        apply core_row_false F S 1
        intro f hf
        change f ∈ ([.triangle false 0 3 7 1, .triangle false 4 6 7 1, .triangle false 3 6 7 1] : List Factor) at hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl
        · exact core_clearance F j k x false 0 3 7 (neg_pos.mpr hD)
        · exact core_clearance F j k x false 4 6 7 (neg_pos.mpr hK)
        · exact core_clearance F j k x false 3 6 7 (neg_pos.mpr hH)
      · exfalso
        apply core_row_false F S 2
        intro f hf
        change f ∈ ([.triangle true 4 6 7 1, .triangle false 0 3 7 1, .triangle false 3 6 7 1] : List Factor) at hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl
        · exact core_clearance F j k x true 4 6 7 hK
        · exact core_clearance F j k x false 0 3 7 (neg_pos.mpr hD)
        · exact core_clearance F j k x false 3 6 7 (neg_pos.mpr hH)
    · exact hD
  · rcases nK.lt_or_gt with hK | hK
    · exact (no_positive_negative F S hH hK).elim
    · exfalso
      apply core_row_false F S 0
      intro f hf
      change f ∈ ([.triangle true 2 4 6 3, .triangle true 3 6 7 1] : List Factor) at hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact core_subdivision F j k x 2 4 6 7 (x_inside_BFP F S hK)
      · exact core_clearance F j k x true 3 6 7 hH

private theorem dfx_positive {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {j k x : Fin 3} {R : Point} (F : CaseData P b l p r) (S : RightSupport P b r j k x R)
    (hD : 0 < sarea ptD (P (r j)) (P (r x))) :
    0 < sarea ptD (P (r k)) (P (r x)) := by
  have nH := core_ne F S 3 6 7 (by decide) (by decide) (by decide)
  have nK := core_ne F S 4 6 7 (by decide) (by decide) (by decide)
  have nD := core_ne F S 0 4 7 (by decide) (by decide) (by decide)
  have nE := core_ne F S 1 4 7 (by decide) (by decide) (by decide)
  change sarea (P (r j)) (P p) (P (r x)) ≠ 0 at nH
  change sarea (P (r k)) (P p) (P (r x)) ≠ 0 at nK
  change sarea ptD (P (r k)) (P (r x)) ≠ 0 at nD
  change sarea (ptE l) (P (r k)) (P (r x)) ≠ 0 at nE
  rcases nD.lt_or_gt with hF | hF
  · exfalso
    rcases nK.lt_or_gt with hK | hK
    · have hH : sarea (P (r j)) (P p) (P (r x)) < 0 := nH.lt_or_gt.resolve_right
        (fun h => no_positive_negative F S h hK)
      apply core_row_false F S 5
      intro f hf
      change f ∈ ([.triangle true 0 3 7 1, .triangle false 0 4 7 1, .triangle false 4 6 7 1, .triangle false 3 6 7 1] : List Factor) at hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact core_clearance F j k x true 0 3 7 hD
      · exact core_clearance F j k x false 0 4 7 (neg_pos.mpr hF)
      · exact core_clearance F j k x false 4 6 7 (neg_pos.mpr hK)
      · exact core_clearance F j k x false 3 6 7 (neg_pos.mpr hH)
    · rcases nE.lt_or_gt with hE | hE
      · apply core_row_false F S 3
        intro f hf
        change f ∈ ([.triangle true 0 3 7 1, .triangle false 0 4 7 1, .triangle false 1 4 7 1] : List Factor) at hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl
        · exact core_clearance F j k x true 0 3 7 hD
        · exact core_clearance F j k x false 0 4 7 (neg_pos.mpr hF)
        · exact core_clearance F j k x false 1 4 7 (neg_pos.mpr hE)
      · apply core_row_false F S 4
        intro f hf
        change f ∈ ([.triangle true 0 3 7 1, .triangle true 1 4 7 1, .triangle true 4 6 7 1, .triangle false 0 4 7 1] : List Factor) at hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl
        · exact core_clearance F j k x true 0 3 7 hD
        · exact core_clearance F j k x true 1 4 7 hE
        · exact core_clearance F j k x true 4 6 7 hK
        · exact core_clearance F j k x false 0 4 7 (neg_pos.mpr hF)
  · exact hF

/-- The final placements, clearances and sharper coordinate bounds of the core. -/
structure CorePlacement (b l : ℝ) (H F P X : Point) : Prop where
  x_in_DHC : InTriangle X ptD H ptC
  x_in_DFC : InTriangle X ptD F ptC
  x_in_CPF : InTriangle X ptC P F
  dhx : σ ≤ sarea ptD H X
  dfx : σ ≤ sarea ptD F X
  efx : σ ≤ sarea (ptE l) F X
  hpx : sarea H P X ≤ -σ
  fpx : sarea F P X ≤ -σ
  epx : sarea (ptE l) P X ≤ -σ
  gap : 2 * σ ≤ X.2 - F.2
  height : 7 / 20 < X.2
  horizontal : 159 / 250 < X.1

/-- The eight-point core forces the free right point into the three listed triangles. -/
theorem core_placement {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {j k x : Fin 3} {R : Point} (F : CaseData P b l p r) (S : RightSupport P b r j k x R) :
    CorePlacement b l (P (r j)) (P (r k)) (P p) (P (r x)) := by
  let H := P (r j)
  let K := P (r k)
  let L := P p
  let X := P (r x)
  have dh : 0 < sarea ptD H X := dhx_positive F S
  have df : 0 < sarea ptD K X := dfx_positive F S dh
  have cx := right_cell_II F S
  have top : 0 < sarea ptC ptD X := by
    rw [show sarea ptC ptD X = 1 - X.2 by unfold ptC ptD sarea; ring]
    exact sub_pos.mpr (right_below_top F x)
  have inH : InTriangle X ptD H ptC := ⟨dh, cx.1.2.2, top⟩
  have inK : InTriangle X ptD K ptC := ⟨df, cx.2.2.2, top⟩
  have g := fixed_line_signs F S
  have FK : sarea K L X < 0 := by
    by_contra! hn
    have eq := line_identity L X ptD K ptC X
    rw [sarea_self₂₃, mul_zero, sarea_cycle ptD L X, sarea_cycle ptC L X, sarea_cycle K L X] at eq
    linarith only [eq, mul_pos df g.2.1, mul_pos cx.2.2.2 g.1, mul_nonneg top.le hn]
  have HN : sarea H L X < 0 := (core_ne F S 3 6 7 (by decide) (by decide) (by decide)).lt_or_gt.resolve_right
    (fun h => no_positive_negative F S h FK)
  have EF : 0 < sarea (ptE l) K X := right_above_EF_of_negative_PX F S FK
  have dh' : σ ≤ sarea ptD H X := by
    rw [← F.d_eq]
    exact positive_clearance F.floor 0 (r j) (r x) (F.d_eq ▸ dh)
  have df' : σ ≤ sarea ptD K X := by
    rw [← F.d_eq]
    exact positive_clearance F.floor 0 (r k) (r x) (F.d_eq ▸ df)
  have ef' : σ ≤ sarea (ptE l) K X := by
    rw [← F.e_eq]
    exact positive_clearance F.floor 2 (r k) (r x) (F.e_eq ▸ EF)
  have negClear (i : Fin 10) (h : sarea (P i) L X < 0) : sarea (P i) L X ≤ -σ := by
    have hc := positive_clearance F.floor p i (r x) (by rw [sarea_swap₁₂]; exact neg_pos.mpr h)
    rw [sarea_swap₁₂] at hc
    linarith only [hc]
  have ep' : sarea (ptE l) L X ≤ -σ := by
    rw [← F.e_eq]
    exact negClear 2 (F.e_eq ▸ g.2.2.2)
  have fc' : σ ≤ sarea K ptC X := by
    rw [← F.c_eq]
    exact positive_clearance F.floor (r k) 1 (r x) (F.c_eq ▸ cx.2.2.2)
  have eq : sarea ptD K X + sarea K ptC X = X.2 - K.2 := by unfold ptD ptC sarea; ring
  have hGap : 2 * σ ≤ X.2 - K.2 := by linarith only [eq, df', fc']
  have box := core_box F S
  have hy : 7 / 20 < X.2 := by linarith only [hGap, box.f_y_strict]
  have bc := positive_clearance F.floor 1 3 (r x) (by rw [F.c_eq, F.b_eq]; exact cx.2.1)
  rw [F.c_eq, F.b_eq, right_area] at bc
  have u := mul_le_mul_of_nonneg_right box.bottom.1 (sub_nonneg.mpr (F.square (r x)).2.2.2)
  refine ⟨inH, inK, x_inside_CPF F S FK, dh', df', ef', negClear (r j) HN, negClear (r k) FK,
    ep', hGap, hy, ?_⟩
  linarith only [bc, hy, u]

end Heilbronn.Ten.AdjacentCorners.TwoTwoThree
