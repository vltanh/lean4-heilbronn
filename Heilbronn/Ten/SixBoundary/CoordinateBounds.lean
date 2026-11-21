module

public import Heilbronn.Ten.SixBoundary.Placements

/-!
# Common coordinate bounds for six contacts

Both lower contact spans constrain every free point. These bounds and
the signs across the anchor diagonal are shared by the exact-hull and
exterior cases.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary

open Normalization

section
variable {a h b c e f : ℝ} {X : Fin 4 → Point}

/-- The two lower anchor ears already have the competitive clearance. -/
theorem lower_ear_bounds (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X)) :
    93 / 1000 ≤ a * (c - b) ∧ 93 / 1000 ≤ b * (h - a) := by
  obtain ⟨ha, hah, _, hb, hbc, _, _, _, _, _⟩ := hA
  have hu := two_le_abs (area_of_le_min hmin 0 2 3 (by decide) (by decide) (by decide))
  have hv := two_le_abs (area_of_le_min hmin 0 2 1 (by decide) (by decide) (by decide))
  change 2 * (93 / 2000) ≤ |sarea (0, a) (b, 0) (c, 0)| at hu
  change 2 * (93 / 2000) ≤ |sarea (0, a) (b, 0) (0, h)| at hv
  rw [show sarea (0, a) (b, 0) (c, 0) = a * (c - b) by unfold sarea; ring,
    abs_of_pos (mul_pos ha (sub_pos.mpr hbc))] at hu
  rw [show sarea (0, a) (b, 0) (0, h) = b * (h - a) by unfold sarea; ring,
    abs_of_pos (mul_pos hb (sub_pos.mpr hah))] at hv
  exact ⟨by linarith only [hu], by linarith only [hv]⟩

private theorem contact_lower_bound {x : ℝ} (hx : 93 / 1000 ≤ x * (1 - x)) :
    1037 / 10000 < x := by
  by_contra! hn
  have hm : x * (1 - x) ≤ (1037 / 10000) * (1 - 1037 / 10000) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hn)
      (show 0 ≤ 1 - x - 1037 / 10000 by linarith only [hn])]
  linarith only [hx, hm]

/-- Neither of the lower contacts can approach the origin beyond the common rational floor. -/
theorem lower_contacts_gt (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X)) :
    1037 / 10000 < a ∧ 1037 / 10000 < b := by
  obtain ⟨hu, hv⟩ := lower_ear_bounds hA hmin
  obtain ⟨ha, _, hh, hb, _, hc, _, _, _, _⟩ := hA
  have hau := hu.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hc.le _) ha.le)
  have hbv := hv.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hh.le _) hb.le)
  rcases le_total a b with hab | hba
  · have hh := contact_lower_bound (hau.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hab _) ha.le))
    exact ⟨hh, hh.trans_le hab⟩
  · have hh := contact_lower_bound (hbv.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hba _) hb.le))
    exact ⟨hh.trans_le hba, hh⟩

/-- Both coordinates of every free point satisfy the common rational floor. -/
theorem free_coordinates_ge_closed (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (i : Fin 4) (hX : X i ∈ unitSquare) :
    930 / 8963 ≤ (X i).1 ∧ 930 / 8963 ≤ (X i).2 := by
  obtain ⟨ha, hb⟩ := lower_contacts_gt hA hmin
  obtain ⟨hx, hy⟩ := free_span_clearance_closed hA hmin i hX
  obtain ⟨_, _, hh, _, _, hc, _, _, _, _⟩ := hA
  have hL : h - a ≤ 8963 / 10000 := by linarith only [ha, hh]
  have hJ : c - b ≤ 8963 / 10000 := by linarith only [hb, hc]
  exact ⟨by linarith only [hx.trans (mul_le_mul_of_nonneg_right hL hX.1)],
    by linarith only [hy.trans (mul_le_mul_of_nonneg_right hJ hX.2.2.1)]⟩

/-- Both coordinates of every free point satisfy the common rational floor. -/
theorem free_coordinates_ge (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (i : Fin 4) (hX : InOpenSquare (X i)) :
    930 / 8963 ≤ (X i).1 ∧ 930 / 8963 ≤ (X i).2 :=
  free_coordinates_ge_closed hA hmin i ⟨hX.1.le, hX.2.1.le, hX.2.2.1.le, hX.2.2.2.le⟩

/-- The two diagonal endpoints assign opposite signs to the line through a
lower point and a point above the diagonal. -/
theorem lower_upper_cross_signs_closed {P Q : Point} (hA : NAnchors a h b c e f)
    (hP : InOpenSquare P) (hQ : Q ∈ unitSquare)
    (hp : InCell a h b c e f P .lower) (hq : 0 < sarea (0, h) (c, 0) Q) :
    0 < sarea (0, h) P Q ∧ sarea (c, 0) P Q < 0 := by
  obtain ⟨ha, hah, _, hb, hbc, _, _, _, _, _⟩ := hA
  have hd : 0 < sarea (c, 0) (0, h) P := hp.2.2.2
  have hh : c * sarea (0, h) P Q =
      P.1 * sarea (0, h) (c, 0) Q + Q.1 * sarea (c, 0) (0, h) P := by
    unfold sarea
    ring
  have hc : h * (-sarea (c, 0) P Q) =
      P.2 * sarea (0, h) (c, 0) Q + Q.2 * sarea (c, 0) (0, h) P := by
    unfold sarea
    ring
  have hf : 0 < c * sarea (0, h) P Q := hh.symm ▸ add_pos_of_pos_of_nonneg (mul_pos hP.1 hq) (mul_nonneg hQ.1 hd.le)
  have hg : 0 < h * (-sarea (c, 0) P Q) :=
    hc.symm ▸ add_pos_of_pos_of_nonneg (mul_pos hP.2.2.1 hq) (mul_nonneg hQ.2.2.1 hd.le)
  exact ⟨pos_of_mul_pos_right hf (hb.trans hbc).le,
    neg_pos.mp (pos_of_mul_pos_right hg (ha.trans hah).le)⟩

/-- The two diagonal endpoints assign opposite signs to the line through a
lower point and a point above the diagonal. -/
theorem lower_upper_cross_signs {P Q : Point} (hA : NAnchors a h b c e f)
    (hP : InOpenSquare P) (hQ : InOpenSquare Q)
    (hp : InCell a h b c e f P .lower) (hq : 0 < sarea (0, h) (c, 0) Q) :
    0 < sarea (0, h) P Q ∧ sarea (c, 0) P Q < 0 :=
  lower_upper_cross_signs_closed hA hP ⟨hQ.1.le, hQ.2.1.le, hQ.2.2.1.le, hQ.2.2.2.le⟩ hp hq

end

end Heilbronn.Ten.SixBoundary
