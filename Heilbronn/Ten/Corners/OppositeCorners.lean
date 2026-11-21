module

public import Heilbronn.Ten.Corners.EndpointSeven
public import Heilbronn.Ten.Setup.Families

/-!
# Cells of a half-square with two opposite occupied corners

Section 1 of `n10/hand/OPPOSITE_CORNERS.md`, after the endpoint count.
The five-cell geometry is shared with the nine-point proof. The smaller
clearance requires the two-interior-point triangle bound in the pair
exclusions.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OppositeCorners

open Heilbronn.Nine.OppositeCorners

/-- The two points cannot occupy opposite noncentral cells or share a
noncentral cell. -/
theorem cell_pair_exclusions (h f : ℝ) (hh : 0 < h) (hh1 : h < 1) (hf : 0 < f) (hf1 : f < 1)
    (P Q : Point) (hP : P ∈ halfSquare) (hQ : Q ∈ halfSquare)
    (hmin : 93 / 2000 ≤ minTriangleArea (halfSquareConfig h f P Q)) :
    ¬ (CellI h f P ∧ CellIII h f Q) ∧ ¬ (CellI h f P ∧ CellI h f Q) ∧
      ¬ (CellIII h f P ∧ CellIII h f Q) := by
  have hs : (0 : ℝ) < 93 / 1000 := by norm_num
  have hmin' : (93 / 1000 : ℝ) / 2 ≤ minTriangleArea (halfSquareConfig h f P Q) := by linarith
  have hP' := hmin'.trans (min_anchor_le h f P Q).1
  have hQ' := hmin'.trans (min_anchor_le h f P Q).2
  obtain ⟨-, -, -, -, -, -, hfs, hab⟩ := anchor_area_bounds h f _ hh hh1 hf hf1 hs P hP hP'
  have hsqrt : (3 / 2 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · exact fun ⟨hPI, hQIII⟩ => Endpoint.not_I_III hh hh1 hf hf1 hP hQ
      (hmin.trans (min_anchor_le h f P Q).1) (hmin.trans (min_anchor_le h f P Q).2) hPI hQIII
  · rintro ⟨hPI, hQI⟩
    have t1 := inTri_AFH hh hh1 hf hf1 hs hP hP' hPI.1 hPI.2.2
    have t2 := inTri_AFH hh hh1 hf hf1 hs hQ hQ' hQI.1 hQI.2.2
    have m5 : (93 / 2000 : ℝ) ≤ minTriangleArea ![(0, 0), (f, 1), (0, h), P, Q] :=
      hmin.trans (Heilbronn.Nine.OppositeCorners.min_sub _ 0 3 2 4 5 (by decide))
    have b := two_ccw (by norm_num) t1 t2 m5
    rw [show sarea (0, 0) (f, 1) (0, h) = h * f by unfold sarea; ring] at b
    have b' : 7 * (93 / 1000 : ℝ) ≤ h * f := by linarith only [b, hsqrt]
    have hc := (cs_poly hh.le hh1.le hf.le hf1.le (by norm_num) b' hab).2
    norm_num at hc
  · rintro ⟨hPIII, hQIII⟩
    have t1 := inTri_EFH hh hh1 hf hf1 hs hP hP' hPIII.2.1 hPIII.2.2
    have t2 := inTri_EFH hh hh1 hf hf1 hs hQ hQ' hQIII.2.1 hQIII.2.2
    have m5 : (93 / 2000 : ℝ) ≤ minTriangleArea ![(1, 1), (f, 1), (0, h), P, Q] :=
      hmin.trans (Heilbronn.Nine.OppositeCorners.min_sub _ 1 3 2 4 5 (by decide))
    have b := two_ccw (by norm_num) t1 t2 m5
    rw [show sarea (1, 1) (f, 1) (0, h) = (1 - h) * (1 - f) by unfold sarea; ring] at b
    have b' : 7 * (93 / 1000 : ℝ) ≤ (1 - h) * (1 - f) := by linarith only [b, hsqrt]
    have hc := (cs_poly hh.le hh1.le hf.le hf1.le (by norm_num) hfs b').2
    norm_num at hc

/-- Each half has a central point. The other point is in one of the three
surviving cells. -/
theorem central_mate (h f : ℝ) (hh : 0 < h) (hh1 : h < 1) (hf : 0 < f) (hf1 : f < 1)
    (P Q : Point) (hP : P ∈ halfSquare) (hQ : Q ∈ halfSquare)
    (hmin : 93 / 2000 ≤ minTriangleArea (halfSquareConfig h f P Q)) :
    CellII h f P ∨ CellII h f Q := by
  have hP' := hmin.trans (min_anchor_le h f P Q).1
  have hQ' := hmin.trans (min_anchor_le h f P Q).2
  have hx := cell_pair_exclusions h f hh hh1 hf hf1 P Q hP hQ hmin
  have hy := cell_pair_exclusions h f hh hh1 hf hf1 Q P hQ hP (by
    rwa [min_swap])
  rcases Endpoint.three_cells_cover hh hh1 hf hf1 hP hP' with hI | hII | hIII
  · rcases Endpoint.three_cells_cover hh hh1 hf hf1 hQ hQ' with qI | qII | qIII
    · exact (hx.2.1 ⟨hI, qI⟩).elim
    · exact Or.inr qII
    · exact (hx.1 ⟨hI, qIII⟩).elim
  · exact Or.inl hII
  · rcases Endpoint.three_cells_cover hh hh1 hf hf1 hQ hQ' with qI | qII | qIII
    · exact (hy.1 ⟨qI, hIII⟩).elim
    · exact Or.inr qII
    · exact (hx.2.2 ⟨hIII, qIII⟩).elim

/-- Indices of the four free points strictly above the occupied diagonal. -/
def upper (P : Fin 10 → Point) : Finset (Fin 10) := by
  classical
  exact Finset.univ.filter fun i => 6 ≤ i.val ∧ (P i).1 < (P i).2

/-- Indices of the four free points strictly below the occupied diagonal. -/
def lower (P : Fin 10 → Point) : Finset (Fin 10) := by
  classical
  exact Finset.univ.filter fun i => 6 ≤ i.val ∧ (P i).2 < (P i).1

private theorem mem_upper {P : Fin 10 → Point} {i : Fin 10} :
    i ∈ upper P ↔ 6 ≤ i.val ∧ (P i).1 < (P i).2 := by classical simp [upper]

private theorem mem_lower {P : Fin 10 → Point} {i : Fin 10} :
    i ∈ lower P ↔ 6 ≤ i.val ∧ (P i).2 < (P i).1 := by classical simp [lower]

open Nine.CornerFamilies (lowerTriangle)

private theorem at_most_two_below {P : Fin 10 → Point}
    (hP : ∀ i, P i ∈ unitSquare)
    (hmin : 93 / 2000 ≤ minTriangleArea P)
    {B D : Fin 10} (hB : B.val < 6) (hD : D.val < 6)
    (hB₀ : B ≠ 0) (hB₁ : B ≠ 1) (hD₀ : D ≠ 0) (hD₁ : D ≠ 1) (hBD : B ≠ D)
    (hA : P 0 = (0, 0)) (hE : P 1 = (1, 1))
    (hBl : P B ∈ lowerTriangle) (hDl : P D ∈ lowerTriangle) :
    (lower P).card ≤ 2 := by
  by_contra! hcount
  obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.1 hcount
  rw [mem_lower] at hi hj hk
  let σ : Fin 7 → Fin 10 := ![0, 1, B, D, i, j, k]
  have not_anchor (u : Fin 10) (hu : 6 ≤ u.val) :
      u ≠ 0 ∧ u ≠ 1 ∧ u ≠ B ∧ u ≠ D := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> subst u <;> simp_all <;> omega
  have hinj : Function.Injective σ := by
    rw [← List.nodup_ofFn]
    simp [σ, List.ofFn_succ]
    have ni := not_anchor i hi.1
    have nj := not_anchor j hj.1
    have nk := not_anchor k hk.1
    tauto
  have isLower (u : Fin 10) (hu : (P u).2 < (P u).1) : P u ∈ lowerTriangle :=
    ⟨(hP u).2.2.1, hu.le, (hP u).2.1⟩
  have hsub (u : Fin 7) : (P ∘ σ) u ∈ lowerTriangle := by
    fin_cases u
    · change P 0 ∈ lowerTriangle
      rw [hA]
      norm_num [lowerTriangle]
    · change P 1 ∈ lowerTriangle
      rw [hE]
      norm_num [lowerTriangle]
    · exact hBl
    · exact hDl
    · exact isLower i hi.2
    · exact isLower j hj.2
    · exact isLower k hk.2
  have hlt := EndpointSeven.endpoint_seven (P ∘ σ) hsub 0 1 hA hE
  exact (not_lt_of_ge (hmin.trans (le_min_comp (by decide) P hinj))) hlt

/-- The endpoint-seven theorem fixes the diagonal split of every competitive
normalized configuration with opposite corners to two points on either side. -/
theorem diagonal_balance {P : Fin 10 → Point} (hP : IsC2 P)
    (hmin : 93 / 2000 ≤ minTriangleArea P) :
    (upper P).card = 2 ∧ (lower P).card = 2 := by
  classical
  obtain ⟨h, b, d, f, W, X, Y, Z, ⟨hd, hdh, hh, hf, hfb, hb⟩,
    hW, hX, hY, hZ, -, -, rfl⟩ := hP
  let P := c2Config h b d f W X Y Z
  have hrs : ∀ i, P i ∈ unitSquare := by
    intro i
    fin_cases i
    exacts [by norm_num [P, c2Config, unitSquare], by norm_num [P, c2Config, unitSquare],
      ⟨le_rfl, zero_le_one, hd.le.trans hdh, hh.le⟩,
      ⟨hf.le.trans hfb, hb.le, le_rfl, zero_le_one⟩,
      ⟨zero_le_one, le_rfl, hd.le, hdh.trans hh.le⟩,
      ⟨hf.le, hfb.trans hb.le, zero_le_one, le_rfl⟩, hW, hX, hY, hZ]
  have hl : (lower P).card ≤ 2 :=
    at_most_two_below hrs hmin (B := 3) (D := 4) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
      ⟨le_rfl, hf.le.trans hfb, hb.le⟩ ⟨hd.le, hdh.trans hh.le, le_rfl⟩
  let swap : SquareSymmetry := ⟨true, false, false⟩
  have hupper : upper P = lower (swap.apply ∘ P) := by
    ext i
    rw [mem_upper, mem_lower]
    rfl
  have hss (i : Fin 10) : (swap.apply ∘ P) i ∈ unitSquare := swap.apply_mem (hrs i)
  have hmins : 93 / 2000 ≤ minTriangleArea (swap.apply ∘ P) := by
    rwa [SquareSymmetry.minTriangleArea_comp]
  have hu : (upper P).card ≤ 2 := by
    rw [hupper]
    exact at_most_two_below hss hmins (B := 2) (D := 5) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
      ⟨le_rfl, hd.le.trans hdh, hh.le⟩ ⟨hf.le, hfb.trans hb.le, le_rfl⟩
  have hdisj : Disjoint (upper P) (lower P) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact lt_asymm (mem_upper.1 hi).2 (mem_lower.1 hj).2
  have hcover : upper P ∪ lower P = {6, 7, 8, 9} := by
    ext i
    rw [Finset.mem_union, mem_upper, mem_lower]
    have hi : i ∈ ({6, 7, 8, 9} : Finset (Fin 10)) ↔ 6 ≤ i.val := by fin_cases i <;> decide
    rw [hi]
    refine ⟨fun h => h.elim And.left And.left, fun hi => ?_⟩
    have h0 : i ≠ 0 := by intro e; subst i; contradiction
    have h1 : i ≠ 1 := by intro e; subst i; contradiction
    have hp : 0 < minTriangleArea P := (by norm_num : (0 : ℝ) < 93 / 2000).trans_le hmin
    have hn := sarea_ne_zero_of_min_pos hp 0 1 i (by decide) h1.symm h0.symm
    have he : sarea (P 0) (P 1) (P i) = (P i).2 - (P i).1 := by
      change sarea (0, 0) (1, 1) (P i) = _
      unfold sarea
      ring
    rw [he] at hn
    exact (lt_or_gt_of_ne (Ne.symm (sub_ne_zero.mp hn))).imp (And.intro hi) (And.intro hi)
  have hsum : (upper P).card + (lower P).card = 4 := by
    rw [← Finset.card_union_of_disjoint hdisj, hcover]
    decide
  change (upper P).card = 2 ∧ (lower P).card = 2
  exact ⟨by omega, by omega⟩

end Heilbronn.Ten.OppositeCorners
