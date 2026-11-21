module

public import Heilbronn.Nine.Corners.CornerFamilies.SupportTriangle
public import Heilbronn.Ten.Hulls.TriangleOccupancy

/-!
# Eight points with two diagonal endpoints

An actual triangular hull is ruled out by triangle occupancy. In the other
case the supporting triangle maps to the upper half of the square with two
additional anchors. Their three line signs leave cells I–III, with I and III
mutually exclusive. The four remaining points are then strictly inside one
actual triangle. This is the eight-point argument of THREE_CORNERS.md, §§1–4.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.Endpoint

open Nine.OppositeCorners
open Nine.CornerFamilies

private def s : ℝ := 93 / 1000

private theorem s_pos : 0 < s := by norm_num [s]

/-- Both of the two disjoint anchor triangles cannot have doubled area at least
three times the threshold. -/
private theorem not_both_anchor_large {h f : ℝ} (hh : 0 < h) (hh1 : h < 1) (hf : 0 < f) (hf1 : f < 1)
    (h₁ : 3 * s ≤ h * f) (h₂ : 3 * s ≤ (1 - h) * (1 - f)) : False := by
  have hc := (cs_poly hh.le hh1.le hf.le hf1.le (by norm_num [s] : 0 ≤ 3 * s) h₁ h₂).2
  norm_num [s] at hc

/-- At the ten-point threshold, the single-point cells IV and V are empty. -/
theorem three_cells_cover {h f : ℝ} (hh : 0 < h) (hh1 : h < 1) (hf : 0 < f) (hf1 : f < 1)
    {X : Point} (hX : X ∈ halfSquare) (hm : 93 / 2000 ≤ minTriangleArea (anchorConfig h f X)) :
    CellI h f X ∨ CellII h f X ∨ CellIII h f X := by
  have hm' : s / 2 ≤ minTriangleArea (anchorConfig h f X) := by unfold s; linarith
  rcases Nine.OppositeCorners.five_cells_cover h f s hh hh1 hf hf1 s_pos X hX hm' with hI | hII | hIII | hIV | hV
  · exact Or.inl hI
  · exact Or.inr (Or.inl hII)
  · exact Or.inr (Or.inr hIII)
  · obtain ⟨h₁, h₂⟩ := cellIV_anchor_bounds h f s hh hh1 hf hf1 s_pos X hX hm' hIV
    exact (not_both_anchor_large hh hh1 hf hf1 h₁ h₂).elim
  · obtain ⟨h₁, h₂, -⟩ := cellV_ratio_bounds h f s hh hh1 hf hf1 s_pos X hX hm' hV
    have hroot : Real.sqrt 5 < 123 / 55 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    unfold s at h₁
    linarith only [h₁, h₂, hroot]

/-- A point of cell I and one of cell III cannot both occur. -/
theorem not_I_III {h f : ℝ} (hh : 0 < h) (hh1 : h < 1) (hf : 0 < f) (hf1 : f < 1)
    {X Y : Point} (hX : X ∈ halfSquare) (hY : Y ∈ halfSquare)
    (hmX : 93 / 2000 ≤ minTriangleArea (anchorConfig h f X))
    (hmY : 93 / 2000 ≤ minTriangleArea (anchorConfig h f Y))
    (hI : CellI h f X) (hIII : CellIII h f Y) : False := by
  have hmX' : s / 2 ≤ minTriangleArea (anchorConfig h f X) := by unfold s; linarith
  have hmY' : s / 2 ≤ minTriangleArea (anchorConfig h f Y) := by unfold s; linarith
  exact not_both_anchor_large hh hh1 hf hf1
    (AFH_bound hmX' (inTri_AFH hh hh1 hf hf1 s_pos hX hmX' hI.1 hI.2.2))
    (EFH_bound hmY' (inTri_EFH hh hh1 hf hf1 s_pos hY hmY' hIII.2.1 hIII.2.2))

/-- A point with positive K clearance is strictly inside the anchor triangle AEH. -/
theorem in_AEH {h f : ℝ} (hh : 0 < h) (hh1 : h < 1) (hf : 0 < f) (hf1 : f < 1)
    {X : Point} (hX : X ∈ halfSquare) (hm : 93 / 2000 ≤ minTriangleArea (anchorConfig h f X))
    (hK : 0 < lineK h X) : InTriangle X (0, 0) (1, 1) (0, h) := by
  obtain ⟨hw, hx, -, -, -, -, -, -⟩ := anchor_area_bounds h f s hh hh1 hf hf1 s_pos X hX (by unfold s; linarith only [hm])
  refine ⟨?_, hK, ?_⟩
  · simpa [sarea, sub_pos] using s_pos.trans_le hw
  · simpa [sarea] using s_pos.trans_le hx

/-- A point with negative L clearance is strictly inside the anchor triangle AEF. -/
theorem in_AEF {h f : ℝ} (hh : 0 < h) (hh1 : h < 1) (hf : 0 < f) (hf1 : f < 1)
    {X : Point} (hX : X ∈ halfSquare) (hm : 93 / 2000 ≤ minTriangleArea (anchorConfig h f X))
    (hL : lineL f X < 0) : InTriangle X (0, 0) (1, 1) (f, 1) := by
  obtain ⟨hw, -, hy, -, -, -, -, -⟩ := anchor_area_bounds h f s hh hh1 hf hf1 s_pos X hX (by unfold s; linarith only [hm])
  refine ⟨?_, ?_, ?_⟩
  · simpa [sarea, sub_pos] using s_pos.trans_le hw
  · have he : sarea (1, 1) (f, 1) X = (1 - f) * (1 - X.2) := by unfold sarea; ring
    rw [he]; exact s_pos.trans_le hy
  · rw [sarea_swap₁₂ (0, 0) (f, 1) X]
    exact neg_pos.mpr hL

/-- Four free points with the four anchors in the upper half-square cannot reach the threshold. -/
theorem halfSquare_eight {Q : Fin 8 → Point} (hQ : ∀ i, Q i ∈ halfSquare)
    {a e p q : Fin 8} (ha : Q a = (0, 0)) (he : Q e = (1, 1))
    {h f : ℝ} (hp : Q p = (0, h)) (hq : Q q = (f, 1))
    (hh : 0 < h) (hh1 : h < 1) (hf : 0 < f) (hf1 : f < 1)
    (hae : a ≠ e) (hpa : p ≠ a) (hpe : p ≠ e) (hqa : q ≠ a) (hqe : q ≠ e) (hpq : p ≠ q) :
    minTriangleArea Q < 93 / 2000 := by
  by_contra! hmin
  classical
  let R := (((Finset.univ : Finset (Fin 8)).erase a).erase e |>.erase p).erase q
  have hR : R.card = 4 := by
    simp only [R]
    rw [Finset.card_erase_of_mem (by simp [hqa, hqe, hpq.symm]),
      Finset.card_erase_of_mem (by simp [hpa, hpe]),
      Finset.card_erase_of_mem (by simp [hae.symm]), Finset.card_erase_of_mem (by simp)]
    decide
  have hsquare (i : Fin 8) : Q i ∈ unitSquare := by
    obtain ⟨h₁, h₂, h₃⟩ := hQ i
    exact ⟨h₁, h₂.trans h₃, h₁.trans h₂, h₃⟩
  have hm (i : Fin 8) (hi : i ∈ R) : 93 / 2000 ≤ minTriangleArea (anchorConfig h f (Q i)) := by
    have him : i ≠ q ∧ i ≠ p ∧ i ≠ e ∧ i ≠ a := by simpa [R] using hi
    obtain ⟨hiq, hip, hie, hia⟩ := him
    have hinj : Function.Injective ![a, e, p, q, i] := by
      rw [← List.nodup_ofFn]
      simp [List.ofFn_succ]
      tauto
    exact min_sub hmin _ ![a, e, p, q, i] (by decide) hinj (fun j => by
      fin_cases j <;> simp [anchorConfig, ha, he, hp, hq])
  have hcell (i : Fin 8) (hi : i ∈ R) : CellI h f (Q i) ∨ CellII h f (Q i) ∨ CellIII h f (Q i) :=
    three_cells_cover hh hh1 hf hf1 (hQ i) (hm i hi)
  have hRle (j : Fin 8) (hj : 0 < sarea (Q a) (Q e) (Q j))
      (h : ∀ i ∈ R, InTriangle (Q i) (Q a) (Q e) (Q j)) : False := by
    have hc := TriangleOccupancy.ncard_inside_le_three hsquare hmin hj
    have hmap : (↑R : Set (Fin 8)) ⊆ {i | InTriangle (Q i) (Q a) (Q e) (Q j)} := h
    have hle := Set.ncard_le_ncard hmap
    rw [Set.ncard_coe_finset, hR] at hle
    omega
  by_cases hI : ∃ i ∈ R, CellI h f (Q i)
  · obtain ⟨j, hj, hjI⟩ := hI
    apply hRle p (by rw [ha, he, hp]; simpa [sarea] using hh)
    intro i hi
    rw [ha, he, hp]
    apply in_AEH hh hh1 hf hf1 (hQ i) (hm i hi)
    rcases hcell i hi with h | h | h
    · exact h.2.1
    · exact h.2.1
    · exact (not_I_III hh hh1 hf hf1 (hQ j) (hQ i) (hm j hj) (hm i hi) hjI h).elim
  · apply hRle q (by rw [ha, he, hq]; simpa [sarea, sub_pos] using hf1)
    intro i hi
    rw [ha, he, hq]
    apply in_AEF hh hh1 hf hf1 (hQ i) (hm i hi)
    rcases hcell i hi with h | h | h
    · exact (hI ⟨i, hi, h⟩).elim
    · exact h.1
    · exact h.1

/-- Exclusion for an upper half-square with its diagonal endpoints and the other
two support contacts. -/
def HalfSquareExclusion (n : ℕ) : Prop :=
  ∀ (Q : Fin n → Point), (∀ i, Q i ∈ halfSquare) →
    ∀ {a e p q : Fin n}, Q a = (0, 0) → Q e = (1, 1) →
    ∀ {h f : ℝ}, Q p = (0, h) → Q q = (f, 1) →
    0 < h → h < 1 → 0 < f → f < 1 →
    a ≠ e → p ≠ a → p ≠ e → q ≠ a → q ≠ e → p ≠ q →
    minTriangleArea Q < 93 / 2000

/-- A lower half-square containing the diagonal endpoints is excluded after
excluding its nontriangular normalization. An actual triangular hull already
contradicts triangle occupancy when there are seven or more points. -/
theorem endpoint_of_halfSquare {n : ℕ} (hn : 7 ≤ n) (upper : HalfSquareExclusion n)
    (P : Fin n → Point) (hP : ∀ i, P i ∈ lowerTriangle)
    (a c : Fin n) (ha : P a = (0, 0)) (hc : P c = (1, 1)) :
    minTriangleArea P < 93 / 2000 := by
  by_contra! hm
  have hpos := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 93 / 2000) hm
  have hac : a ≠ c := by intro h; rw [h, hc] at ha; norm_num at ha
  rcases support_normal_form (by omega) P hP a c ha hc hpos with htri | hanchors
  · obtain ⟨r, hra, hrc, hr⟩ := htri
    have nABC := sarea_ne_zero_of_min_pos hpos a r c hra.symm hrc hac
    have hARC : 0 < sarea (P a) (P r) (P c) := by
      rw [ha, hc] at nABC ⊢
      simp only [sarea, sub_zero, mul_one] at nABC ⊢
      exact lt_of_le_of_ne (sub_nonneg.2 (hP r).2.1) (fun h => nABC h.symm)
    have hsquare (i : Fin n) : P i ∈ unitSquare := by
      obtain ⟨h₁, h₂, h₃⟩ := hP i
      exact ⟨h₁.trans h₂, h₃, h₁, h₂.trans h₃⟩
    have hocc := TriangleOccupancy.ncard_inside_le_three hsquare hm hARC
    let U := (((Finset.univ : Finset (Fin n)).erase a).erase c).erase r
    have hUc : 4 ≤ U.card := by
      simp only [U]
      rw [Finset.card_erase_of_mem (by simp [hra, hrc]), Finset.card_erase_of_mem (by simp [hac.symm]),
        Finset.card_erase_of_mem (by simp)]
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    have hsub : (↑U : Set (Fin n)) ⊆ {i | InTriangle (P i) (P a) (P r) (P c)} := by
      intro i hi
      have hi' : i ≠ r ∧ i ≠ c ∧ i ≠ a := by
        change i ∈ U at hi
        simpa only [U, Finset.mem_erase, Finset.mem_univ, and_true] using hi
      obtain ⟨hir, hic, hia⟩ := hi'
      have n1 := sarea_ne_zero_of_min_pos hpos a r i hra.symm hir.symm hia.symm
      have n2 := sarea_ne_zero_of_min_pos hpos r c i hrc hic.symm hir.symm
      have n3 := sarea_ne_zero_of_min_pos hpos c a i hac.symm hia.symm hic.symm
      have hi'' := hr i
      rw [← ha, ← hc] at hi''
      rcases hi'' with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact ⟨lt_of_le_of_ne h1 n1.symm, lt_of_le_of_ne h2 n2.symm, lt_of_le_of_ne h3 n3.symm⟩
      · have e := sarea_add_sarea_add_sarea (P a) (P r) (P c) (P i)
        linarith only [e, h1, h2, h3, hARC]
    have hh := Set.ncard_le_ncard hsub
    rw [Set.ncard_coe_finset] at hh
    omega
  · obtain ⟨Q, p, q, h, f, hpa, hpc, hqa, hqc, hpq, hh, hh1, hf, hf1,
      hQ, e0, e1, e2, e3, harea⟩ := hanchors
    exact (not_lt_of_ge (hm.trans harea)) (upper Q hQ e0 e1 e2 e3 hh hh1 hf hf1 hac hpa hpc hqa hqc hpq)

/-- Eight points in the lower half-square including both diagonal endpoints have least
triangle area strictly less than 93/2000. -/
theorem endpoint_eight (P : Fin 8 → Point) (hP : ∀ i, P i ∈ lowerTriangle)
    (a c : Fin 8) (ha : P a = (0, 0)) (hc : P c = (1, 1)) :
    minTriangleArea P < 93 / 2000 :=
  endpoint_of_halfSquare (by decide) (fun _ => halfSquare_eight) P hP a c ha hc

end Heilbronn.Ten.Endpoint
