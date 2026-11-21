module

public import Heilbronn.Ten.SixBoundary.Catalogue
public import Heilbronn.Ten.SixBoundary.Nonagon

/-!
# Three occupied exterior caps

The six contacts and one point from each exterior cap give nine turns
of the signs in `Nonagon.lean`. This rules out both IRTL and BRTL
regardless of the fourth free point's position.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary

open Normalization ConvexTurns
open Nine.SixBoundary (transpose)
open scoped BigOperators

private theorem right_coordinates {a h b c e f : ℝ} {R : Point}
    (hA : NAnchors a h b c e f) (hR : InOpenSquare R)
    (hr : InCell a h b c e f R .right) :
    c < R.1 ∧ R.2 < e := by
  have hr₀ : 0 < sarea (1, e) (c, 0) R := hr.1
  have he := hA.1.trans_le hA.2.2.2.2.2.2.1
  have hc := hA.2.2.2.2.2.1
  have hu : (1 - c) * R.2 < e * (R.1 - c) := by unfold sarea at hr₀; nlinarith only [hr₀]
  refine ⟨?_, ?_⟩
  · exact sub_pos.mp (pos_of_mul_pos_right ((mul_pos (sub_pos.mpr hc) hR.2.2.1).trans hu) he.le)
  · have hp := hu.trans (mul_lt_mul_of_pos_left (sub_lt_sub_right hR.2.1 c) he)
    exact lt_of_mul_lt_mul_left (by simpa only [mul_comm e (1 - c)] using hp) (sub_nonneg.mpr hc.le)

private theorem top_coordinates {a h b c e f : ℝ} {T : Point}
    (hA : NAnchors a h b c e f) (hT : InOpenSquare T)
    (ht : InCell a h b c e f T .top) : f < T.1 ∧ e < T.2 := by
  obtain ⟨_, _, hh, _, _, hc, _, heh, _, hfc⟩ := hA
  have hΔ : 0 < sarea (f, 1) (1, e) T := ht.1
  have hx : (1 - f) * (1 - T.2) < (1 - e) * (T.1 - f) := by
    unfold sarea at hΔ
    nlinarith only [hΔ]
  have hy : (1 - e) * (1 - T.1) < (1 - f) * (T.2 - e) := by
    unfold sarea at hΔ
    nlinarith only [hΔ]
  have he₁ := sub_pos.mpr (heh.trans_lt hh)
  have hf₁ := sub_pos.mpr (hfc.trans_lt hc)
  exact ⟨sub_pos.mp (pos_of_mul_pos_right ((mul_pos hf₁ (sub_pos.mpr hT.2.2.2)).trans hx) he₁.le),
    sub_pos.mp (pos_of_mul_pos_right ((mul_pos he₁ (sub_pos.mpr hT.2.1)).trans hy) hf₁.le)⟩

private def edge (P Q : Point) : Point := (Q.1 - P.1, Q.2 - P.2)

private theorem cross_edge (P Q R : Point) : cross (edge P Q) (edge Q R) = sarea P Q R := by
  simp [cross, edge, sarea]
  ring

/-- One point in each of the three exterior caps is impossible. -/
theorem not_all_three_caps {a h b c e f : ℝ} {X : Fin 4 → Point}
    (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hR : InOpenSquare (X i)) (hT : InOpenSquare (X j)) (hL : InOpenSquare (X k))
    (hr : InCell a h b c e f (X i) .right) (ht : InCell a h b c e f (X j) .top)
    (hl : InCell a h b c e f (X k) .left) : False := by
  let R := X i
  let T := X j
  let L := X k
  obtain ⟨hrx, hry⟩ := right_coordinates hA hR hr
  obtain ⟨htx, hty⟩ := top_coordinates hA hT ht
  have hLs : InOpenSquare (transpose L) := ⟨hL.2.2.1, hL.2.2.2, hL.1, hL.2.1⟩
  obtain ⟨hly, hlx⟩ := right_coordinates (anchors_transpose hA) hLs (inCell_transpose hl)
  obtain ⟨ha, hah, _, hb, hbc, _, _, _, _, _⟩ := hA
  let P : Fin 9 → Point := ![(0, a), (b, 0), (c, 0), R, (1, e), T, (f, 1), L, (0, h)]
  let sel : Fin 9 → Fin 10 := ![0, 2, 3, freeIndex i, 4, freeIndex j, 5, freeIndex k, 1]
  have hsel : Function.Injective sel := by
    rw [← List.nodup_ofFn]
    simp [sel, List.ofFn_succ, freeIndex_injective.eq_iff, hij, hik, hjk,
      freeIndex_ne_anchor _ (show (1 : Fin 10).val < 6 by decide),
      freeIndex_ne_anchor _ (show (4 : Fin 10).val < 6 by decide),
      freeIndex_ne_anchor _ (show (5 : Fin 10).val < 6 by decide),
      (freeIndex_ne_anchor _ (show (0 : Fin 10).val < 6 by decide)).symm,
      (freeIndex_ne_anchor _ (show (2 : Fin 10).val < 6 by decide)).symm,
      (freeIndex_ne_anchor _ (show (3 : Fin 10).val < 6 by decide)).symm,
      (freeIndex_ne_anchor _ (show (4 : Fin 10).val < 6 by decide)).symm,
      (freeIndex_ne_anchor _ (show (5 : Fin 10).val < 6 by decide)).symm]
  have hm : 93 / 2000 ≤ minTriangleArea P := min_sub hmin P sel (by decide) hsel (fun l => by
    fin_cases l <;> first | rfl | simp [P, sel, R, T, L])
  let v : Fin 9 → Point := fun l => edge (P l) (P (l + 1))
  have hdir : NineEdgeDirections v := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
      ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · change 0 < b - 0; rwa [sub_zero]
    · change 0 - a < 0; rwa [zero_sub, neg_neg_iff_pos]
    · exact sub_pos.mpr hbc
    · change (0 : ℝ) - 0 = 0; exact sub_self _
    · exact sub_pos.mpr hrx
    · change R.2 - 0 > 0; rw [sub_zero]; exact hR.2.2.1
    · exact sub_pos.mpr hR.2.1
    · exact sub_pos.mpr hry
    · exact sub_neg.mpr hT.2.1
    · exact sub_pos.mpr hty
    · exact sub_neg.mpr htx
    · exact sub_pos.mpr hT.2.2.2
    · exact sub_neg.mpr hlx
    · exact sub_neg.mpr hL.2.2.2
    · change (0 : ℝ) - L.1 < 0; rw [zero_sub]; exact neg_neg_of_pos hL.1
    · exact sub_neg.mpr hly
    · change (0 : ℝ) - 0 = 0; exact sub_self _
    · exact sub_neg.mpr hah
  have hx : ∑ l, |(v l).1| ≤ 2 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change |b - 0| + (|c - b| + (|R.1 - c| + (|1 - R.1| + (|T.1 - 1| +
      (|f - T.1| + (|L.1 - f| + (|0 - L.1| + |(0 : ℝ) - 0|))))))) ≤ 2
    rw [abs_of_pos (show 0 < b - 0 from hdir.edge0.1),
      abs_of_pos (sub_pos.mpr hbc), abs_of_pos (sub_pos.mpr hrx),
      abs_of_pos (sub_pos.mpr hR.2.1), abs_of_neg (sub_neg.mpr hT.2.1),
      abs_of_neg (sub_neg.mpr htx), abs_of_neg (show L.1 - f < 0 from hdir.edge6.1),
      abs_of_neg (show 0 - L.1 < 0 from hdir.edge7.1), sub_self, abs_zero]
    linarith
  have hy : ∑ l, |(v l).2| ≤ 2 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change |0 - a| + (|(0 : ℝ) - 0| + (|R.2 - 0| + (|e - R.2| + (|T.2 - e| +
      (|1 - T.2| + (|L.2 - 1| + (|h - L.2| + |a - h|))))))) ≤ 2
    rw [abs_of_neg (show 0 - a < 0 from hdir.edge0.2), sub_self, abs_zero,
      abs_of_pos (show 0 < R.2 - 0 from hdir.edge2.2),
      abs_of_pos (sub_pos.mpr hry), abs_of_pos (sub_pos.mpr hty),
      abs_of_pos (sub_pos.mpr hT.2.2.2), abs_of_neg (sub_neg.mpr hL.2.2.2),
      abs_of_neg (show h - L.2 < 0 from hdir.edge7.2), abs_of_neg (sub_neg.mpr hah)]
    linarith
  have hpos (l : Fin 9) : 0 < sarea (P l) (P (l + 1)) (P (l + 1 + 1)) := by
    fin_cases l
    · change 0 < sarea (0, a) (b, 0) (c, 0)
      unfold sarea
      nlinarith only [mul_pos ha (sub_pos.mpr hbc)]
    · change 0 < sarea (b, 0) (c, 0) R
      unfold sarea
      nlinarith only [mul_pos (sub_pos.mpr hbc) hR.2.2.1]
    · change 0 < sarea (c, 0) R (1, e)
      rw [sarea_cycle (1, e) (c, 0) R]
      exact hr.1
    · change 0 < sarea R (1, e) T
      rw [← cross_edge]
      unfold edge cross
      exact sub_pos.mpr ((mul_neg_of_pos_of_neg (sub_pos.mpr hry) (sub_neg.mpr hT.2.1)).trans
        (mul_pos (sub_pos.mpr hR.2.1) (sub_pos.mpr hty)))
    · change 0 < sarea (1, e) T (f, 1)
      rw [sarea_cycle (f, 1) (1, e) T]
      exact ht.1
    · change 0 < sarea T (f, 1) L
      rw [← cross_edge]
      unfold edge cross
      exact sub_pos.mpr ((mul_neg_of_pos_of_neg (sub_pos.mpr hT.2.2.2) (sub_neg.mpr hlx)).trans
        (mul_pos_of_neg_of_neg (sub_neg.mpr htx) (sub_neg.mpr hL.2.2.2)))
    · change 0 < sarea (f, 1) L (0, h)
      rw [sarea_cycle (0, h) (f, 1) L]
      exact hl.1
    · change 0 < sarea L (0, h) (0, a)
      unfold sarea
      nlinarith only [mul_pos hL.1 (sub_pos.mpr hah)]
    · change 0 < sarea (0, h) (0, a) (b, 0)
      unfold sarea
      nlinarith only [mul_pos hb (sub_pos.mpr hah)]
  have hc (l : Fin 9) : 93 / 1000 ≤ cross (v l) (v (l + 1)) := by
    change 93 / 1000 ≤ cross (edge (P l) (P (l + 1))) (edge (P (l + 1)) (P (l + 1 + 1)))
    rw [cross_edge]
    have ha := two_mul_le_sarea_of_nonneg (by norm_num : (0 : ℝ) < 93 / 2000) (hpos l).le
      (area_of_le_min hm l (l + 1) (l + 1 + 1)
        (by fin_cases l <;> decide) (by fin_cases l <;> decide) (by fin_cases l <;> decide))
    linarith only [ha]
  have hu := nonagon_turn_bound (by norm_num : (0 : ℝ) < 93 / 1000) hdir hx hy hc
  norm_num at hu

/-- The count condition corresponding to IRTL and BRTL. -/
theorem not_three_cap_counts {a h b c e f : ℝ} {X : Fin 4 → Point}
    (hA : NAnchors a h b c e f) (hX : ∀ i, InOpenSquare (X i))
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (hr : 0 < cellCount a h b c e f X .right) (ht : 0 < cellCount a h b c e f X .top)
    (hl : 0 < cellCount a h b c e f X .left) : False := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hr
  obtain ⟨j, hj⟩ := Finset.card_pos.mp ht
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hl
  have hright := mem_cellIndices.mp hi
  have htop := mem_cellIndices.mp hj
  have hleft := mem_cellIndices.mp hk
  have hne {l : Fin 4} {u v : Cell} (huv : u ≠ v)
      (hu : InCell a h b c e f (X l) u) (hv : InCell a h b c e f (X l) v) : False := by
    obtain ⟨w, _, hw⟩ := free_placement hA hmin l (hX l)
    exact huv ((hw u hu).trans (hw v hv).symm)
  exact not_all_three_caps hA hmin
    (fun he => hne (by decide) (he ▸ hright) htop)
    (fun he => hne (by decide) (he ▸ hright) hleft)
    (fun he => hne (by decide) (he ▸ htop) hleft)
    (hX i) (hX j) (hX k) hright htop hleft

end Heilbronn.Ten.SixBoundary
