module

public import Heilbronn.Ten.SixBoundary.LowerPair
public import Heilbronn.Ten.Corners.EndpointCentral

/-!
# The lower support cells

After normalizing the two diagonal endpoints `H,C`, the other two lower
anchors become the side contacts of the anchored half-square. Its
three surviving cells give the central and mixed placements.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary

open Normalization
open Nine.CornerFamilies (lowerTriangle)
open Nine.SixBoundary (transpose InT0)
open Nine.OppositeCorners (CellI CellII CellIII anchorConfig halfSquareConfig halfSquare min_anchor_le)
open Nine.TypeII (HSNormal hsNormal_five_cells sqrt_add_sqrt_le_one)

/-- Support cells I, II, and III, in the order with diagonal endpoints `H,C`. -/
inductive SupportCell
  | I | II | III
  deriving DecidableEq

/-- Physical triangles corresponding to the three cells of the lower support triangle. -/
def InLowerSupportCell (a h b c : ℝ) (P : Point) : SupportCell → Prop
  | .I => InTriangle P (0, h) (0, a) (b, 0) ∧ InTriangle P (0, h) (0, a) (c, 0)
  | .II => InTriangle P (0, h) (b, 0) (c, 0) ∧ InTriangle P (0, h) (0, a) (c, 0)
  | .III => InTriangle P (c, 0) (0, a) (b, 0) ∧ InTriangle P (0, h) (b, 0) (c, 0)

/-- Transposition exchanges the two outer support cells. -/
def SupportCell.transpose : SupportCell → SupportCell
  | .I => .III
  | .II => .II
  | .III => .I

theorem inLowerSupportCell_transpose {a h b c : ℝ} {P : Point} {u : SupportCell}
    (hP : InLowerSupportCell a h b c P u) :
    InLowerSupportCell b c a h (transpose P) u.transpose := by
  cases u <;> simp only [InLowerSupportCell, SupportCell.transpose, InTriangle] at hP ⊢
  all_goals
    obtain ⟨⟨h₁, h₂, h₃⟩, ⟨h₄, h₅, h₆⟩⟩ := hP
    unfold sarea Nine.SixBoundary.transpose at *
    exact ⟨⟨by linarith only [h₁,h₂,h₃,h₄,h₅,h₆], by linarith only [h₁,h₂,h₃,h₄,h₅,h₆],
      by linarith only [h₁,h₂,h₃,h₄,h₅,h₆]⟩, by linarith only [h₁,h₂,h₃,h₄,h₅,h₆],
      by linarith only [h₁,h₂,h₃,h₄,h₅,h₆], by linarith only [h₁,h₂,h₃,h₄,h₅,h₆]⟩

section HalfSquare

variable {η ξ : ℝ} {P Q : Point}

private theorem support_min (h : 93 / 2000 ≤ minTriangleArea (anchorConfig η ξ P)) :
    (93 / 1000) / 2 ≤ minTriangleArea (Nine.TypeII.hsConfig η ξ P) := by
  change (93 / 1000) / 2 ≤ minTriangleArea (anchorConfig η ξ P)
  linarith only [h]

private theorem support_products (hη : 0 < η) (hη1 : η < 1) (hξ : 0 < ξ) (hξ1 : ξ < 1)
    (hmin : 93 / 2000 ≤ minTriangleArea (halfSquareConfig η ξ P Q)) :
    93 / 1000 ≤ η * ξ ∧ 93 / 1000 ≤ (1 - η) * (1 - ξ) := by
  have ha := two_le_abs (area_of_le_min hmin 0 3 2 (by decide) (by decide) (by decide))
  have hb := two_le_abs (area_of_le_min hmin 1 3 2 (by decide) (by decide) (by decide))
  change 2 * (93 / 2000) ≤ |sarea (0, 0) (ξ, 1) (0, η)| at ha
  change 2 * (93 / 2000) ≤ |sarea (1, 1) (ξ, 1) (0, η)| at hb
  rw [show sarea (0, 0) (ξ, 1) (0, η) = η * ξ by unfold sarea; ring,
    abs_of_pos (mul_pos hη hξ)] at ha
  rw [show sarea (1, 1) (ξ, 1) (0, η) = (1 - η) * (1 - ξ) by unfold sarea; ring,
    abs_of_pos (mul_pos (sub_pos.mpr hη1) (sub_pos.mpr hξ1))] at hb
  exact ⟨by linarith only [ha], by linarith only [hb]⟩

private theorem not_both_large (hη : 0 < η) (hη1 : η < 1) (hξ : 0 < ξ) (hξ1 : ξ < 1) :
    ¬ (7 * (93 / 1000) ≤ η * ξ ∧ 93 / 1000 ≤ (1 - η) * (1 - ξ)) ∧
      ¬ (93 / 1000 ≤ η * ξ ∧ 7 * (93 / 1000) ≤ (1 - η) * (1 - ξ)) := by
  have hs := sqrt_add_sqrt_le_one hη.le hη1.le hξ.le hξ1.le
  have hsmall {v : ℝ} (hv : 93 / 1000 ≤ v) : (3 / 10 : ℝ) < Real.sqrt v := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith only [hv]
  have hbig {v : ℝ} (hv : 7 * (93 / 1000) ≤ v) : (4 / 5 : ℝ) < Real.sqrt v := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith only [hv]
  constructor
  · rintro ⟨h₁, h₂⟩
    linarith only [hs, hbig h₁, hsmall h₂]
  · rintro ⟨h₁, h₂⟩
    linarith only [hs, hsmall h₁, hbig h₂]

private theorem not_same_outer_cell (hη : 0 < η) (hη1 : η < 1) (hξ : 0 < ξ) (hξ1 : ξ < 1)
    (hP : P ∈ halfSquare) (hQ : Q ∈ halfSquare)
    (hmin : 93 / 2000 ≤ minTriangleArea (halfSquareConfig η ξ P Q)) :
    ¬ (CellI η ξ P ∧ CellI η ξ Q) ∧ ¬ (CellIII η ξ P ∧ CellIII η ξ Q) := by
  have hp := hmin.trans (min_anchor_le η ξ P Q).1
  have hq := hmin.trans (min_anchor_le η ξ P Q).2
  have hnP : HSNormal η ξ P := ⟨hη, hη1, hξ, hξ1, hP⟩
  have hnQ : HSNormal η ξ Q := ⟨hη, hη1, hξ, hξ1, hQ⟩
  have h₀ : (0 : ℝ) < 93 / 1000 := by norm_num
  have hP' := hsNormal_five_cells hnP h₀ (support_min hp)
  have hQ' := hsNormal_five_cells hnQ h₀ (support_min hq)
  have hsqrt : (3 / 2 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  obtain ⟨ht₁, ht₂⟩ := support_products hη hη1 hξ hξ1 hmin
  refine ⟨?_, ?_⟩
  · rintro ⟨hpI, hqI⟩
    have h₁ := (hP'.2.1 hpI).1
    have h₂ := (hQ'.2.1 hqI).1
    have hm : 93 / 2000 ≤ minTriangleArea ![(0, 0), (ξ, 1), (0, η), P, Q] :=
      hmin.trans (Nine.OppositeCorners.min_sub (halfSquareConfig η ξ P Q) 0 3 2 4 5 (by decide))
    have hbound := twoInteriorPointLemma (0, 0) (ξ, 1) (0, η) P Q (Or.inl h₁)
      (Or.inl h₂) (93 / 2000) (by norm_num) hm
    rw [triangleArea_eq, show sarea (0, 0) (ξ, 1) (0, η) = η * ξ by unfold sarea; ring,
      abs_of_pos (mul_pos hη hξ)] at hbound
    exact (not_both_large hη hη1 hξ hξ1).1 ⟨by linarith only [hbound, hsqrt], ht₂⟩
  · rintro ⟨hpIII, hqIII⟩
    have h₁ := (hP'.2.2.2.1 hpIII).1
    have h₂ := (hQ'.2.2.2.1 hqIII).1
    have hm : 93 / 2000 ≤ minTriangleArea ![(1, 1), (ξ, 1), (0, η), P, Q] :=
      hmin.trans (Nine.OppositeCorners.min_sub (halfSquareConfig η ξ P Q) 1 3 2 4 5 (by decide))
    have hbound := twoInteriorPointLemma (1, 1) (ξ, 1) (0, η) P Q (Or.inl h₁)
      (Or.inl h₂) (93 / 2000) (by norm_num) hm
    rw [triangleArea_eq, show sarea (1, 1) (ξ, 1) (0, η) = (1 - η) * (1 - ξ) by unfold sarea; ring,
      abs_of_pos (mul_pos (sub_pos.mpr hη1) (sub_pos.mpr hξ1))] at hbound
    exact (not_both_large hη hη1 hξ hξ1).2 ⟨ht₁, by linarith only [hbound, hsqrt]⟩

private def NormalCell (η ξ : ℝ) (P : Point) : SupportCell → Prop
  | .I => CellI η ξ P
  | .II => CellII η ξ P
  | .III => CellIII η ξ P

private theorem normal_pair (hη : 0 < η) (hη1 : η < 1) (hξ : 0 < ξ) (hξ1 : ξ < 1)
    (hP : P ∈ halfSquare) (hQ : Q ∈ halfSquare)
    (hmin : 93 / 2000 ≤ minTriangleArea (halfSquareConfig η ξ P Q)) :
    ∃ u v : SupportCell, NormalCell η ξ P u ∧ NormalCell η ξ Q v ∧ (u = .II ∨ v = .II) := by
  have hp := hmin.trans (min_anchor_le η ξ P Q).1
  have hq := hmin.trans (min_anchor_le η ξ P Q).2
  have hP' := Endpoint.three_cells_cover hη hη1 hξ hξ1 hP hp
  have hQ' := Endpoint.three_cells_cover hη hη1 hξ hξ1 hQ hq
  obtain ⟨hI, hIII⟩ := not_same_outer_cell hη hη1 hξ hξ1 hP hQ hmin
  rcases hP' with hpI | hpII | hpIII <;> rcases hQ' with hqI | hqII | hqIII
  · exact (hI ⟨hpI, hqI⟩).elim
  · exact ⟨.I, .II, hpI, hqII, Or.inr rfl⟩
  · exact (Endpoint.not_I_III hη hη1 hξ hξ1 hP hQ hp hq hpI hqIII).elim
  · exact ⟨.II, .I, hpII, hqI, Or.inl rfl⟩
  · exact ⟨.II, .II, hpII, hqII, Or.inl rfl⟩
  · exact ⟨.II, .III, hpII, hqIII, Or.inl rfl⟩
  · exact (Endpoint.not_I_III hη hη1 hξ hξ1 hQ hP hq hp hqI hpIII).elim
  · exact ⟨.III, .II, hpIII, hqII, Or.inr rfl⟩
  · exact (hIII ⟨hpIII, hqIII⟩).elim

end HalfSquare

private theorem inTriangle_of_affine_reverse {a b c d e f : ℝ} {P U V W : Point}
    (hd : a * d - b * c < 0)
    (hP : InTriangle (affineMap a b c d e f P) (affineMap a b c d e f U)
      (affineMap a b c d e f W) (affineMap a b c d e f V)) : InTriangle P U V W := by
  have back {A B : Point} (hp : 0 < sarea (affineMap a b c d e f A)
      (affineMap a b c d e f B) (affineMap a b c d e f P)) : 0 < sarea B A P := by
    rw [sarea_affineMap] at hp
    rw [sarea_swap₁₂]
    by_contra! hu
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hd.le (by linarith only [hu]))) hp
  exact ⟨back hP.2.2, back hP.2.1, back hP.1⟩

private theorem lower_pair_support_claims {a h b c e f : ℝ} {X : Fin 4 → Point}
    (hA : NAnchors a h b c e f) (hX : ∀ i, X i ∈ unitSquare)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j : Fin 4} (hij : i ≠ j)
    (hi : InCell a h b c e f (X i) .lower) (hj : InCell a h b c e f (X j) .lower) :
    (∃ u v : SupportCell, InLowerSupportCell a h b c (X i) u ∧
      InLowerSupportCell a h b c (X j) v ∧ (u = .II ∨ v = .II)) ∧
    (InLowerSupportCell a h b c (X i) .II → InLowerSupportCell a h b c (X j) .II →
      897 / 1000 < h * c ∧ (39 / 50) ^ 2 * (h * c) < (h - a) * (c - b)) := by
  have hlower := lower_pair_area hA hmin hij hi hj
  obtain ⟨ha, hah, hh, hb, hbc, hc, _, _, _, _⟩ := hA
  have hh0 := ha.trans hah
  have hc0 := hb.trans hbc
  let η := 1 - a / h
  let ξ := b / c
  have hη : 0 < η := sub_pos.mpr ((div_lt_one hh0).mpr hah)
  have hη1 : η < 1 := sub_lt_self _ (div_pos ha hh0)
  have hξ : 0 < ξ := div_pos hb hc0
  have hξ1 : ξ < 1 := (div_lt_one hc0).mpr hbc
  let M := affineMap (1 / c) 0 0 (-1 / h) 0 1
  have hnorm (P : Point) : M P = (P.1 / c, 1 - P.2 / h) := by
    apply Prod.ext <;> simp [M, affineMap] <;> ring
  have hH : M (0, h) = (0, 0) := by rw [hnorm]; simp [div_self hh0.ne']
  have hC : M (c, 0) = (1, 1) := by rw [hnorm]; simp [div_self hc0.ne']
  have hA : M (0, a) = (0, η) := by rw [hnorm]; simp [η]
  have hB : M (b, 0) = (ξ, 1) := by rw [hnorm]; simp [ξ]
  have hmem (k : Fin 4) (hk : InCell a h b c e f (X k) .lower) : M (X k) ∈ halfSquare := by
    have hT : InT0 h c (X k) := ⟨(hX k).1, (hX k).2.2.1, hk.2.2.2.le⟩
    have hg := image_mem_lowerTriangle hh0 hc0 hT
    have heq : affineMap 0 (-1 / h) (1 / c) 0 1 0 (X k) = transpose (M (X k)) := by
      rw [hnorm]
      apply Prod.ext <;> simp [affineMap, Nine.SixBoundary.transpose] <;> ring
    rw [heq] at hg
    exact hg
  have hS : 93 / 2000 ≤ minTriangleArea ![(0, h), (c, 0), (0, a), (b, 0), X i, X j] :=
    min_selected (m := 4) (n := 2) (by decide) hmin ![1, 3, 0, 2] ![i, j]
      (by decide) (by decide) (by rw [← List.nodup_ofFn]; simp [List.ofFn_succ, hij]) _ (by
        rw [Fin.forall_fin_add]
        constructor
        · intro l
          rw [Fin.append_left]
          fin_cases l <;> rfl
        · intro l
          rw [Fin.append_right, Function.comp_apply, sixConfig_freeIndex]
          fin_cases l <;> rfl)
  have hcomp : M ∘ ![(0, h), (c, 0), (0, a), (b, 0), X i, X j] =
      halfSquareConfig η ξ (M (X i)) (M (X j)) := by
    funext l
    fin_cases l
    · exact hH
    · exact hC
    · exact hA
    · exact hB
    · rfl
    · rfl
  have hdet : 1 / c * (-1 / h) - 0 * 0 = -(1 / (h * c)) := by
    field_simp
    ring
  have hprod : 0 < h * c := mul_pos hh0 hc0
  have hd : 1 / c * (-1 / h) - 0 * 0 < 0 := by
    rw [hdet]
    exact neg_neg_of_pos (div_pos one_pos hprod)
  have hscale : 1 ≤ 1 / (h * c) := (le_div_iff₀ hprod).mpr (by
    simpa using mul_le_mul hh.le hc.le hc0.le zero_le_one)
  have hratio : minTriangleArea (halfSquareConfig η ξ (M (X i)) (M (X j))) =
      minTriangleArea ![(0, h), (c, 0), (0, a), (b, 0), X i, X j] / (h * c) := by
    rw [← hcomp]
    change minTriangleArea
      (affineMap (1 / c) 0 0 (-1 / h) 0 1 ∘ ![(0, h), (c, 0), (0, a), (b, 0), X i, X j]) = _
    rw [minTriangleArea_affineMap, hdet, abs_neg, abs_of_pos (div_pos one_pos hprod)]
    ring
  have hF : 93 / 2000 ≤ minTriangleArea (halfSquareConfig η ξ (M (X i)) (M (X j))) := by
    rw [hratio, ← one_mul (minTriangleArea _), ← div_mul_eq_mul_div]
    exact hS.trans (le_mul_of_one_le_left (minTriangleArea_nonneg _) hscale)
  have hphys (l : Fin 4) (hlt : InCell a h b c e f (X l) .lower)
      (hm : 93 / 2000 ≤ minTriangleArea (anchorConfig η ξ (M (X l))))
      (u : SupportCell) (hu : NormalCell η ξ (M (X l)) u) :
      InLowerSupportCell a h b c (X l) u := by
    have hN : HSNormal η ξ (M (X l)) := ⟨hη, hη1, hξ, hξ1, hmem l hlt⟩
    have hf := hsNormal_five_cells hN (by norm_num : (0 : ℝ) < 93 / 1000) (support_min hm)
    cases u
    · obtain ⟨h₁, h₂⟩ := hf.2.1 hu
      change InTriangle (M (X l)) (0, 0) (ξ, 1) (0, η) at h₁
      change InTriangle (M (X l)) (0, 0) (1, 1) (0, η) at h₂
      rw [← hH, ← hB, ← hA] at h₁
      rw [← hH, ← hC, ← hA] at h₂
      exact ⟨inTriangle_of_affine_reverse hd h₁, inTriangle_of_affine_reverse hd h₂⟩
    · obtain ⟨h₁, h₂⟩ := hf.2.2.1 hu
      change InTriangle (M (X l)) (0, 0) (1, 1) (ξ, 1) at h₁
      change InTriangle (M (X l)) (0, 0) (1, 1) (0, η) at h₂
      rw [← hH, ← hC, ← hB] at h₁
      rw [← hH, ← hC, ← hA] at h₂
      exact ⟨inTriangle_of_affine_reverse hd h₁, inTriangle_of_affine_reverse hd h₂⟩
    · obtain ⟨h₁, h₂⟩ := hf.2.2.2.1 hu
      change InTriangle (M (X l)) (1, 1) (ξ, 1) (0, η) at h₁
      change InTriangle (M (X l)) (0, 0) (1, 1) (ξ, 1) at h₂
      rw [← hC, ← hB, ← hA] at h₁
      rw [← hH, ← hC, ← hB] at h₂
      exact ⟨inTriangle_of_affine_reverse hd h₁, inTriangle_of_affine_reverse hd h₂⟩
  constructor
  · obtain ⟨u, v, hu, hv, hcent⟩ := normal_pair hη hη1 hξ hξ1 (hmem i hi) (hmem j hj) hF
    exact ⟨u, v, hphys i hi (hF.trans (min_anchor_le _ _ _ _).1) u hu,
      hphys j hj (hF.trans (min_anchor_le _ _ _ _).2) v hv, hcent⟩
  · intro hci hcj
    have hmaps (P Q R : Point) :
        sarea (M P) (M Q) (M R) = (1 / c * (-1 / h) - 0 * 0) * sarea P Q R :=
      sarea_affineMap _ _ _ _ _ _ _ _ _
    have hcentral (k : Fin 4) (hk : InCell a h b c e f (X k) .lower)
        (hk' : InLowerSupportCell a h b c (X k) .II) : CellII η ξ (M (X k)) := by
      refine ⟨?_, ?_, ?_⟩
      · change sarea (0, 0) (ξ, 1) (M (X k)) < 0
        rw [← hH, ← hB, hmaps]
        exact mul_neg_of_neg_of_pos hd hk'.1.1
      · change 0 < sarea (1, 1) (0, η) (M (X k))
        rw [← hC, ← hA, hmaps, sarea_swap₁₂ (0, a) (c, 0)]
        exact mul_pos_of_neg_of_neg hd (neg_neg_of_pos hk'.2.2.1)
      · change sarea (0, η) (ξ, 1) (M (X k)) < 0
        rw [← hA, ← hB, hmaps]
        exact mul_neg_of_neg_of_pos hd hk.2.1
    have hPi := hcentral i hi hci
    have hPj := hcentral j hj hcj
    have hstrict := EndpointCentral.minTriangleArea_lt hη hη1 hξ hξ1
      (hmem i hi) (hmem j hj) hPi hPj
    have hlarge : 897 / 1000 < h * c := by
      rw [hratio, div_lt_iff₀ hprod] at hstrict
      linarith only [hS, hstrict]
    refine ⟨hlarge, ?_⟩
    let t : ℝ := (93 / 1000) / (h * c)
    have htlo : 93 / 1000 ≤ t := by
      apply (le_div_iff₀ hprod).mpr
      have hp := (le_div_iff₀ hprod).mp hscale
      rw [one_mul] at hp
      simpa using mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 93 / 1000)
    have hthi : t ≤ 7 / 64 := (div_le_iff₀ hprod).mpr (by linarith only [hlower])
    have htm : t / 2 ≤ minTriangleArea (halfSquareConfig η ξ (M (X i)) (M (X j))) := by
      rw [hratio]
      change ((93 / 1000) / (h * c)) / 2 ≤ _
      rw [show ((93 / 1000) / (h * c)) / 2 = (93 / 2000) / (h * c) by ring]
      exact div_le_div_of_nonneg_right hS hprod.le
    obtain ⟨hr, hquad⟩ := EndpointCentral.central_quadratic hη hη1 hξ hξ1
      (by linarith only [htlo]) (hmem i hi) (hmem j hj) htm hPi hPj
    have hneg : (1 + 4 * t) * (39 / 50) ^ 2 - 12 * t * (39 / 50) + 4 * t ^ 2 < 0 := by
      have hneg0 : (1 + 4 * (93 / 1000)) * (39 / 50) ^ 2 -
          12 * (93 / 1000) * (39 / 50) + 4 * (93 / 1000) ^ 2 < (0 : ℝ) := by norm_num
      have hmono : 4 * (39 / 50 : ℝ) ^ 2 - 12 * (39 / 50) + 4 * (t + 93 / 1000) ≤ 0 := by
        linarith only [hthi]
      nlinarith only [hneg0, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr htlo) hmono]
    have hroot : (39 / 50 : ℝ) < Real.sqrt (η * (1 - ξ)) :=
      EndpointCentral.quadratic_floor (by linarith only [htlo]) (by linarith only [hthi]) hr hquad hneg
    have hsq : (39 / 50 : ℝ) ^ 2 < η * (1 - ξ) :=
      (Real.lt_sqrt (by norm_num)).mp hroot
    have heq : η * (1 - ξ) = (h - a) * (c - b) / (h * c) := by
      dsimp [η, ξ]
      field_simp
    rw [heq] at hsq
    exact (lt_div_iff₀ hprod).mp hsq

/-- A pair of lower points always has one in the central support cell.
The other is central or in one of the two opposite side cells. -/
theorem lower_pair_support_cells_closed {a h b c e f : ℝ} {X : Fin 4 → Point}
    (hA : NAnchors a h b c e f) (hX : ∀ i, X i ∈ unitSquare)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j : Fin 4} (hij : i ≠ j)
    (hi : InCell a h b c e f (X i) .lower) (hj : InCell a h b c e f (X j) .lower) :
    ∃ u v : SupportCell, InLowerSupportCell a h b c (X i) u ∧
      InLowerSupportCell a h b c (X j) v ∧ (u = .II ∨ v = .II) :=
  (lower_pair_support_claims hA hX hmin hij hi hj).1

/-- Central lower points give the sharpened lower bounds for the diagonal
container and for the product of the two lower contact spans. -/
theorem central_support_area_closed {a h b c e f : ℝ} {X : Fin 4 → Point}
    (hA : NAnchors a h b c e f) (hX : ∀ i, X i ∈ unitSquare)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j : Fin 4} (hij : i ≠ j)
    (hi : InCell a h b c e f (X i) .lower) (hj : InCell a h b c e f (X j) .lower)
    (hci : InLowerSupportCell a h b c (X i) .II) (hcj : InLowerSupportCell a h b c (X j) .II) :
    897 / 1000 < h * c ∧ (39 / 50) ^ 2 * (h * c) < (h - a) * (c - b) :=
  (lower_pair_support_claims hA hX hmin hij hi hj).2 hci hcj


private theorem square_of_open {P : Point} (hP : InOpenSquare P) : P ∈ unitSquare :=
  ⟨hP.1.le, hP.2.1.le, hP.2.2.1.le, hP.2.2.2.le⟩

/-- A pair of lower points always has one in the central support cell.
The other is central or in one of the two opposite side cells. -/
theorem lower_pair_support_cells {a h b c e f : ℝ} {X : Fin 4 → Point}
    (hA : NAnchors a h b c e f) (hX : ∀ i, InOpenSquare (X i))
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j : Fin 4} (hij : i ≠ j)
    (hi : InCell a h b c e f (X i) .lower) (hj : InCell a h b c e f (X j) .lower) :
    ∃ u v : SupportCell, InLowerSupportCell a h b c (X i) u ∧
      InLowerSupportCell a h b c (X j) v ∧ (u = .II ∨ v = .II) :=
  lower_pair_support_cells_closed hA (fun i => square_of_open (hX i)) hmin hij hi hj

/-- Central lower points give the sharpened lower bounds for the diagonal
container and for the product of the two lower contact spans. -/
theorem central_support_area {a h b c e f : ℝ} {X : Fin 4 → Point}
    (hA : NAnchors a h b c e f) (hX : ∀ i, InOpenSquare (X i))
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j : Fin 4} (hij : i ≠ j)
    (hi : InCell a h b c e f (X i) .lower) (hj : InCell a h b c e f (X j) .lower)
    (hci : InLowerSupportCell a h b c (X i) .II) (hcj : InLowerSupportCell a h b c (X j) .II) :
    897 / 1000 < h * c ∧ (39 / 50) ^ 2 * (h * c) < (h - a) * (c - b) :=
  central_support_area_closed hA (fun i => square_of_open (hX i)) hmin hij hi hj hci hcj

end Heilbronn.Ten.SixBoundary
