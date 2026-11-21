module

public import Heilbronn.Ten.Corners.AdjacentCorners.Normalization
public import Heilbronn.Ten.Hulls.EndpointSubset
public import Heilbronn.Ten.Corners.EndpointSeven
public import Heilbronn.Ten.Construction.Parameters
public import Heilbronn.Nine.TypeII.TypeII.Normalization

/-!
# The four adjacent-corner occupancy rows

The chords from the bottom contact to both top corners split the seven other
points among three triangles. The endpoint and interior occupancy bounds give
the four rows in `n10/hand/TYPE_II.md`, §3.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners

open Heilbronn.Nine.TypeII (ptB ptC ptD ptE IsLeft IsCentral IsRight)
open Heilbronn.Nine.CornerFamilies (lowerTriangle)

/-- The labels other than the two top corners and the bottom contact. -/
def otherLabels : Finset (Fin 10) := ((Finset.univ.erase 0).erase 1).erase 3

open Classical in
/-- The labels in the left container, including the anchor `E`. -/
def leftLabels (b : ℝ) (P : Fin 10 → Point) : Finset (Fin 10) :=
  otherLabels.filter (fun i => IsLeft b (P i))

open Classical in
def centralLabels (b : ℝ) (P : Fin 10 → Point) : Finset (Fin 10) :=
  otherLabels.filter (fun i => IsCentral b (P i))

open Classical in
def rightLabels (b : ℝ) (P : Fin 10 → Point) : Finset (Fin 10) :=
  otherLabels.filter (fun i => IsRight b (P i))

/-- Counts from left to right, using the actual bottom contact of `P`. -/
def typeIICounts (P : Fin 10 → Point) : ℕ × ℕ × ℕ :=
  let b := (P 3).1
  ((leftLabels b P).card, (centralLabels b P).card, (rightLabels b P).card)

private theorem mem_otherLabels (i : Fin 10) : i ∈ otherLabels ↔ i ≠ 3 ∧ i ≠ 1 ∧ i ≠ 0 := by
  simp [otherLabels]

private theorem labels_partition {P : Fin 10 → Point} {b : ℝ}
    (hD : P 0 = ptD) (hC : P 1 = ptC) (hB : P 3 = ptB b)
    (hP : ∀ i, P i ∈ unitSquare) (hpos : 0 < minTriangleArea P) :
    (leftLabels b P).card + (centralLabels b P).card + (rightLabels b P).card = 7 := by
  classical
  have hone (i : Fin 10) (hi : i ∈ otherLabels) :
      ((if IsLeft b (P i) then 1 else 0) + (if IsCentral b (P i) then 1 else 0) +
        (if IsRight b (P i) then 1 else 0) : ℕ) = 1 := by
    obtain ⟨hi3, hi1, hi0⟩ := (mem_otherLabels i).mp hi
    have ha := sarea_ne_zero_of_min_pos hpos 0 3 i (by decide) hi3.symm hi0.symm
    have hb := sarea_ne_zero_of_min_pos hpos 3 1 i (by decide) hi1.symm hi3.symm
    have hc := sarea_ne_zero_of_min_pos hpos 1 0 i (by decide) hi0.symm hi1.symm
    rw [hD, hB] at ha
    rw [hB, hC] at hb
    rw [hC, hD] at hc
    have hc' : 0 < sarea ptC ptD (P i) := by
      apply lt_of_le_of_ne _ hc.symm
      simp [sarea, ptC, ptD]
      linarith [(hP i).2.2.2]
    have hlr : ¬ (IsLeft b (P i) ∧ IsRight b (P i)) := by
      rintro ⟨hl, hr⟩
      simp only [IsLeft, IsRight, sarea, ptB, ptC, ptD] at hl hr
      linarith [(hP i).2.2.1]
    rcases lt_or_gt_of_ne ha with ha | ha
    · have hl : IsLeft b (P i) := ha
      have hn : ¬ IsCentral b (P i) := fun h => not_lt_of_ge h.1.le ha
      have hnr : ¬ IsRight b (P i) := fun hr => hlr ⟨hl, hr⟩
      simp [hl, hn, hnr]
    · rcases lt_or_gt_of_ne hb with hb | hb
      · have hr : IsRight b (P i) := hb
        have hn : ¬ IsCentral b (P i) := fun h => not_lt_of_ge h.2.1.le hb
        have hnl : ¬ IsLeft b (P i) := not_lt_of_ge ha.le
        simp [hr, hn, hnl]
      · have hm : IsCentral b (P i) := ⟨ha, hb, hc'⟩
        simp [hm, show ¬ IsLeft b (P i) from not_lt_of_ge ha.le,
          show ¬ IsRight b (P i) from not_lt_of_ge hb.le]
  simp only [leftLabels, centralLabels, rightLabels, Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl hone]
  simp only [Finset.sum_const, smul_eq_mul, mul_one]
  decide

private theorem endpoint_seven_in_triangle {P : Fin 7 → Point} {A B C : Point}
    (hΔ : 0 < sarea A B C) (hΔ₁ : sarea A B C ≤ 1) (ha : P 0 = A) (hb : P 1 = B)
    (hP : ∀ i, P i ∈ convexHull ℝ ({A, B, C} : Set Point)) : minTriangleArea P < 93 / 2000 := by
  let T := Heilbronn.Nine.TypeII.hsMap A B C
  let g : SquareSymmetry := ⟨true, false, false⟩
  have hmem (i : Fin 7) : g.apply (T (P i)) ∈ lowerTriangle :=
    Heilbronn.Nine.TypeII.hsMap_mem_halfSquare hΔ (hP i)
  have hA : g.apply (T (P 0)) = (0, 0) := by
    rw [ha, show T A = Heilbronn.Nine.TypeII.hsMap A B C A from rfl, Heilbronn.Nine.TypeII.hsMap_U hΔ.ne']; rfl
  have hB : g.apply (T (P 1)) = (1, 1) := by
    rw [hb, show T B = Heilbronn.Nine.TypeII.hsMap A B C B from rfl, Heilbronn.Nine.TypeII.hsMap_V hΔ.ne']; rfl
  have hlt := EndpointSeven.endpoint_seven (g.apply ∘ T ∘ P) hmem 0 1 hA hB
  obtain ⟨a, b, c, d, e, f, hdet, hmap⟩ := Heilbronn.Nine.TypeII.hsMap_affine A B C hΔ.ne'
  rw [SquareSymmetry.minTriangleArea_comp, show T = affineMap a b c d e f from funext (fun p => (hmap p).symm),
    minTriangleArea_affineMap, hdet, abs_of_nonneg (by positivity)] at hlt
  rw [one_div, ← div_eq_inv_mul, div_lt_iff₀ hΔ] at hlt
  linarith

private theorem left_mem {P : Fin 10 → Point} {b : ℝ} (hb : 0 < b) (hP : ∀ i, P i ∈ unitSquare)
    (i : Fin 10) (hi : i ∈ leftLabels b P) :
    P i ∈ convexHull ℝ ({ptB b, ptD, (0, 0)} : Set Point) := by
  classical
  exact Heilbronn.Nine.TypeII.left_mem_TL hb (hP i) (Finset.mem_filter.mp hi).2

private theorem right_mem {P : Fin 10 → Point} {b : ℝ} (hb : b < 1) (hP : ∀ i, P i ∈ unitSquare)
    (i : Fin 10) (hi : i ∈ rightLabels b P) :
    P i ∈ convexHull ℝ ({ptC, ptB b, (1, 0)} : Set Point) := by
  classical
  exact Heilbronn.Nine.TypeII.right_mem_TR hb (hP i) (Finset.mem_filter.mp hi).2

private theorem anchor_not_mem {s : Finset (Fin 10)} (hs : s ⊆ otherLabels) :
    0 ∉ s ∧ 1 ∉ s ∧ 3 ∉ s := by
  have no (i : Fin 10) (hi : i ∉ otherLabels) : i ∉ s := fun h => hi (hs h)
  exact ⟨no 0 (by decide), no 1 (by decide), no 3 (by decide)⟩

private theorem central_card_le {P : Fin 10 → Point} {b : ℝ}
    (hD : P 0 = ptD) (hC : P 1 = ptC) (hB : P 3 = ptB b)
    (hP : ∀ i, P i ∈ unitSquare) (hmin : 93 / 2000 ≤ minTriangleArea P) :
    (centralLabels b P).card ≤ 3 := by
  classical
  have hΔ : 0 < sarea (P 0) (P 3) (P 1) := by rw [hD, hB, hC]; norm_num [sarea, ptB, ptC, ptD]
  have h := TriangleOccupancy.ncard_inside_le_three hP hmin hΔ
  refine le_trans ?_ h
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  intro i hi
  rw [hD, hB, hC]
  exact (Finset.mem_filter.mp hi).2

private theorem left_card_le {P : Fin 10 → Point} {b : ℝ} (hb : 0 < b) (hb2 : b ≤ 1/2)
    (hD : P 0 = ptD) (hB : P 3 = ptB b) (hP : ∀ i, P i ∈ unitSquare)
    (hmin : 93/2000 ≤ minTriangleArea P) : (leftLabels b P).card ≤ 2 := by
  classical
  by_contra! hcard
  obtain ⟨hn0, -, hn3⟩ := anchor_not_mem (Finset.filter_subset _ _ : leftLabels b P ⊆ otherLabels)
  obtain ⟨X, hX, hx⟩ := exists_endpoint_subset (by decide : (3 : Fin 10) ≠ 0) hB hD hn3 hn0
    (left_mem hb hP) (by decide : 1 ≤ 3) hcard
  have ht := Heilbronn.Nine.TypeII.endpointTriangleTheorem _ _ _ _ _ _ (hX 0) (hX 1) (hX 2)
  have hc : Fin.append ![ptB b, ptD] X = ![ptB b, ptD, X 0, X 1, X 2] := by
    funext i; fin_cases i <;> rfl
  rw [← hc, Heilbronn.Nine.TypeII.area_TL b hb] at ht
  have hs : (141/100 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hk : Heilbronn.Nine.TypeII.kEnd < 9/50 := by unfold Heilbronn.Nine.TypeII.kEnd; linarith
  have hmul := mul_lt_mul_of_pos_right hk (by linarith : 0 < b / 2)
  linarith

private theorem right_card_le {P : Fin 10 → Point} {b : ℝ} (hb : 0 < b) (hb1 : b < 1)
    (hC : P 1 = ptC) (hB : P 3 = ptB b) (hP : ∀ i, P i ∈ unitSquare)
    (hmin : 93/2000 ≤ minTriangleArea P) : (rightLabels b P).card ≤ 4 := by
  classical
  by_contra! hcard
  obtain ⟨-, hn1, hn3⟩ := anchor_not_mem (Finset.filter_subset _ _ : rightLabels b P ⊆ otherLabels)
  obtain ⟨X, hX, hx⟩ := exists_endpoint_subset (by decide : (1 : Fin 10) ≠ 3) hC hB hn1 hn3
    (right_mem hb1 hP) (by decide : 1 ≤ 5) hcard
  have hΔ : sarea ptC (ptB b) (1, 0) = 1 - b := by norm_num [sarea, ptB, ptC]
  have hlt := endpoint_seven_in_triangle (A := ptC) (B := ptB b)
    (by rw [hΔ]; linarith) (by rw [hΔ]; linarith)
    (rfl : (Fin.append ![ptC, ptB b] X) 0 = ptC) (rfl : (Fin.append ![ptC, ptB b] X) 1 = ptB b)
    (C := (1, 0)) (fun i => by
      refine Fin.addCases (m := 2) (n := 5) (fun j => ?_) (fun j => ?_) i
      · apply subset_convexHull ℝ
        fin_cases j
        · change ptC ∈ ({ptC, ptB b, (1, 0)} : Set Point)
          simp
        · change ptB b ∈ ({ptC, ptB b, (1, 0)} : Set Point)
          simp
      · simpa using hX j)
  linarith

private theorem left_two_bound {P : Fin 10 → Point} {b : ℝ} (hb : 0 < b)
    (hD : P 0 = ptD) (hB : P 3 = ptB b) (hP : ∀ i, P i ∈ unitSquare)
    (hmin : 93/2000 ≤ minTriangleArea P) (hcard : 2 ≤ (leftLabels b P).card) :
    3 * (93/1000) ≤ b := by
  classical
  obtain ⟨hn0, -, hn3⟩ := anchor_not_mem (Finset.filter_subset _ _ : leftLabels b P ⊆ otherLabels)
  obtain ⟨X, hX, hx⟩ := exists_endpoint_subset (by decide : (3 : Fin 10) ≠ 0) hB hD hn3 hn0
    (left_mem hb hP) (by decide : 1 ≤ 2) hcard
  have ht := (Heilbronn.Nine.TypeII.fourPointEndpointLemma _ _ _ _ _ (hX 0) (hX 1)).1
  have hc : Fin.append ![ptB b, ptD] X = ![ptB b, ptD, X 0, X 1] := by funext i; fin_cases i <;> rfl
  rw [← hc, Heilbronn.Nine.TypeII.area_TL b hb] at ht
  linarith

/-- Four points in the right container require its area to be at least the six-point
triangular-hull constant times the threshold. -/
theorem right_four_bound {P : Fin 10 → Point} {b : ℝ} (hb : b < 1)
    (hC : P 1 = ptC) (hB : P 3 = ptB b) (hP : ∀ i, P i ∈ unitSquare)
    (hmin : 93/2000 ≤ minTriangleArea P) (hcard : 4 ≤ (rightLabels b P).card) :
    (93/1000) * Heilbronn.Nine.TypeII.Γsix ≤ 1 - b := by
  classical
  obtain ⟨-, hn1, hn3⟩ := anchor_not_mem (Finset.filter_subset _ _ : rightLabels b P ⊆ otherLabels)
  obtain ⟨X, hX, hx⟩ := exists_endpoint_subset (by decide : (1 : Fin 10) ≠ 3) hC hB hn1 hn3
    (right_mem hb hP) (by decide : 1 ≤ 4) hcard
  have hΔ : 0 < sarea ptC (ptB b) (1, 0) := by norm_num [sarea, ptB, ptC]; linarith
  have ht := Heilbronn.Nine.TypeII.sixPoint_pos hΔ (hX 0) (hX 1) (hX 2) (hX 3)
  have hc : Fin.append ![ptC, ptB b] X = ![ptC, ptB b, X 0, X 1, X 2, X 3] := by
    funext i; fin_cases i <;> rfl
  rw [← hc, Heilbronn.Nine.TypeII.area_TR b hb] at ht
  have hΓ := Heilbronn.Nine.TypeII.Γsix_pos
  rcases ht with ht | ht
  · have hs : Real.sqrt 5 < (12/5 : ℝ) := by rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num
    have hΓ' : Heilbronn.Nine.TypeII.Γsix < 64/7 := by unfold Heilbronn.Nine.TypeII.Γsix; linarith
    linarith
  · have hΓm := mul_le_mul_of_nonneg_left (hmin.trans hx) hΓ.le
    linarith

/-- At the exclusion threshold a half-normalized Type-II configuration has one of
exactly the four remaining occupancy rows of the hand proof. -/
theorem typeIICounts_four_rows {P : Fin 10 → Point} (hII : IsTypeIIHalf P)
    (hmin : 93/2000 ≤ minTriangleArea P) :
    typeIICounts P ∈ ({(1, 2, 4), (1, 3, 3), (2, 2, 3), (2, 3, 2)} : Finset (ℕ × ℕ × ℕ)) := by
  classical
  obtain ⟨⟨l, b, U, V, W, X, Y, Z, hb, hb1, hl, hl1, hU, hV, hW, hX, hY, hZ, -, -, rfl⟩, hb2⟩ := hII
  let P := typeIIConfig l b U V W X Y Z
  have hD : P 0 = ptD := rfl
  have hC : P 1 = ptC := rfl
  have hE : P 2 = ptE l := rfl
  have hB : P 3 = ptB b := rfl
  have hmem (i : Fin 10) : P i ∈ unitSquare := by
    fin_cases i
    · exact ⟨le_rfl, zero_le_one, zero_le_one, le_rfl⟩
    · exact ⟨zero_le_one, le_rfl, zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one, hl.le, hl1.le⟩
    · exact ⟨hb.le, hb1.le, le_rfl, zero_le_one⟩
    all_goals assumption
  have he : 2 ∈ leftLabels b P := by
    apply Finset.mem_filter.mpr
    refine ⟨by decide, ?_⟩
    rw [hE]
    simp only [IsLeft, sarea, ptB, ptD, ptE]
    nlinarith
  have hleft₀ := Finset.card_pos.mpr ⟨2, he⟩
  have hpos : 0 < minTriangleArea P := (by norm_num : (0 : ℝ) < 93/2000).trans_le hmin
  have hsum := labels_partition hD hC hB hmem hpos
  have hL := left_card_le hb hb2 hD hB hmem hmin
  have hC := central_card_le hD hC hB hmem hmin
  have hR := right_card_le hb hb1 (show P 1 = ptC from rfl) hB hmem hmin
  have hn : ¬ ((leftLabels b P).card = 2 ∧ (rightLabels b P).card = 4) := by
    rintro ⟨h2, h4⟩
    have hlow := left_two_bound hb hD hB hmem hmin h2.ge
    have hhigh := right_four_bound hb1 (show P 1 = ptC from rfl) hB hmem hmin h4.ge
    have hs : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hΓ : (17/2 : ℝ) < Heilbronn.Nine.TypeII.Γsix := by unfold Heilbronn.Nine.TypeII.Γsix; linarith
    linarith
  change ((leftLabels b P).card, (centralLabels b P).card, (rightLabels b P).card) ∈ _
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

end Heilbronn.Ten.AdjacentCorners
