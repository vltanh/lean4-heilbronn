module

public import Heilbronn.Ten.Corners.AdjacentCorners.Counts

/-!
# Labels in the adjacent-corner (2, 2, 3) count
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoTwoThree

open Nine.TypeII (ptB ptC ptD ptE IsLeft IsRight IsCentral)

local notation "σ" => ((93 : ℝ) / 1000)
local notation "t" => ((93 : ℝ) / 2000)

/-- One additional left label and three distinct right labels in the
half-normalized adjacent-corner configuration. -/
structure CaseData (P : Fin 10 → Point) (b l : ℝ) (p : Fin 10) (r : Fin 3 → Fin 10) : Prop where
  bottom_pos : 0 < b
  bottom_half : b ≤ 1 / 2
  left_pos : 0 < l
  left_lt : l < 1
  square : ∀ i, P i ∈ unitSquare
  d_eq : P 0 = ptD
  c_eq : P 1 = ptC
  e_eq : P 2 = ptE l
  b_eq : P 3 = ptB b
  floor : t ≤ minTriangleArea P
  left_label : p ∈ leftLabels b P
  left_extra : p ≠ 2
  right_labels : ∀ i, r i ∈ rightLabels b P
  right_inj : Function.Injective r

/-- The indices left out of the three occupancy counts. -/
theorem other_ne {i : Fin 10} (hi : i ∈ otherLabels) :
    i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 3 := by
  have h : i ≠ 3 ∧ i ≠ 1 ∧ i ≠ 0 := by simpa [otherLabels] using hi
  exact ⟨h.2.2, h.2.1, h.1⟩

theorem CaseData.left_ne {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    (F : CaseData P b l p r) : p ≠ 0 ∧ p ≠ 1 ∧ p ≠ 2 ∧ p ≠ 3 := by
  classical
  obtain ⟨hn0, hn1, hn3⟩ := other_ne (Finset.mem_filter.mp F.left_label).1
  exact ⟨hn0, hn1, F.left_extra, hn3⟩

/-- A point in the square cannot lie in both side triangles. -/
theorem not_left_and_right {b : ℝ} {X : Point} (hX : X ∈ unitSquare) :
    ¬ (IsLeft b X ∧ IsRight b X) := by
  rintro ⟨hL, hR⟩
  simp only [IsLeft, IsRight, sarea, ptB, ptC, ptD] at hL hR
  linarith only [hL, hR, hX.2.2.1]

theorem CaseData.e_left {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    (F : CaseData P b l p r) : IsLeft b (P 2) := by
  rw [F.e_eq]
  have h : sarea ptD (ptB b) (ptE l) = -(b * (1 - l)) := by unfold ptD ptB ptE sarea; ring
  change sarea ptD (ptB b) (ptE l) < 0
  rw [h]
  exact neg_neg_of_pos (mul_pos F.bottom_pos (sub_pos.mpr F.left_lt))

theorem CaseData.right_ne {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    (F : CaseData P b l p r) (i : Fin 3) : r i ≠ 0 ∧ r i ≠ 1 ∧ r i ≠ 2 ∧ r i ≠ 3 ∧ r i ≠ p := by
  classical
  obtain ⟨hn, hri⟩ := Finset.mem_filter.mp (F.right_labels i)
  obtain ⟨h0, h1, h3⟩ := other_ne hn
  refine ⟨h0, h1, ?_, h3, ?_⟩
  · intro he
    rw [he] at hri
    exact not_left_and_right (F.square 2) ⟨F.e_left, hri⟩
  · intro he
    rw [he] at hri
    exact not_left_and_right (F.square p) ⟨(Finset.mem_filter.mp F.left_label).2, hri⟩

/-- Positive actual triangles meet the doubled threshold. -/
theorem positive_clearance {n : ℕ} {P : Fin n → Point}
    (h : t ≤ minTriangleArea P) (i j k : Fin n) (hp : 0 < sarea (P i) (P j) (P k)) :
    σ ≤ sarea (P i) (P j) (P k) := by
  have hi : i ≠ j := by rintro rfl; rw [sarea_self₁₂] at hp; exact lt_irrefl _ hp
  have hj : j ≠ k := by rintro rfl; rw [sarea_self₂₃] at hp; exact lt_irrefl _ hp
  have hk : i ≠ k := by rintro rfl; rw [sarea_self₁₃] at hp; exact lt_irrefl _ hp
  linarith only [sarea_ge_of_le_min_of_pos (by norm_num) h i j k hp hi hj hk]

/-- Choose the actual labels from the indicated count. -/
theorem case_data {P : Fin 10 → Point} (hII : IsTypeIIHalf P)
    (hmin : t ≤ minTriangleArea P) (hc : typeIICounts P = (2, 2, 3)) :
    ∃ b l p r, CaseData P b l p r := by
  classical
  obtain ⟨⟨l, b, U, V, W, X, Y, Z, hb, hb1, hl, hl1, hU, hV, hW, hX, hY, hZ, -, -, rfl⟩, hb2⟩ := hII
  let Q := typeIIConfig l b U V W X Y Z
  have hD : Q 0 = ptD := rfl
  have hC : Q 1 = ptC := rfl
  have hE : Q 2 = ptE l := rfl
  have hB : Q 3 = ptB b := rfl
  have hLeft : (leftLabels b Q).card = 2 := congrArg Prod.fst hc
  have hRight : (rightLabels b Q).card = 3 := congrArg (fun u => u.2.2) hc
  have hsq (i : Fin 10) : Q i ∈ unitSquare := by
    fin_cases i
    · exact ⟨le_rfl, zero_le_one, zero_le_one, le_rfl⟩
    · exact ⟨zero_le_one, le_rfl, zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one, hl.le, hl1.le⟩
    · exact ⟨hb.le, hb1.le, le_rfl, zero_le_one⟩
    all_goals assumption
  have he : (2 : Fin 10) ∈ leftLabels b Q := by
    refine Finset.mem_filter.mpr ⟨by decide, ?_⟩
    change sarea ptD (ptB b) (Q 2) < 0
    rw [hE]
    have h : sarea ptD (ptB b) (ptE l) = -(b * (1 - l)) := by unfold ptD ptB ptE sarea; ring
    rw [h]
    exact neg_neg_of_pos (mul_pos hb (sub_pos.mpr hl1))
  obtain ⟨a, d, had, hpair⟩ := Finset.card_eq_two.mp hLeft
  have hEither : (2 : Fin 10) = a ∨ 2 = d := by rw [hpair] at he; simpa using he
  have hp : ∃ p ∈ leftLabels b Q, p ≠ 2 := by
    rcases hEither with h | h
    · exact ⟨d, by simp [hpair], by rw [h]; exact had.symm⟩
    · exact ⟨a, by simp [hpair], by rw [h]; exact had⟩
  obtain ⟨p, hp, hp2⟩ := hp
  let r := (rightLabels b Q).orderEmbOfFin hRight
  exact ⟨b, l, p, r, hb, hb2, hl, hl1, hsq, hD, hC, hE, hB, hmin, hp, hp2,
    fun i => Finset.orderEmbOfFin_mem _ _ i, r.injective⟩

end Heilbronn.Ten.AdjacentCorners.TwoTwoThree
