module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.Upper
public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Signs

/-! Geometric sign deductions in the opposite-side crossing tables. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps

open Cover
open Nine.SixBoundaryTwoSideUpper (octagonXY sarea_bary)
open Nine.SixBoundary (transpose)
open TwoLowerSide (vertices)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X

theorem Placement.actual_noncollinear (p : Placement a h b c e f X)
    (i j k : Fin 10) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    sarea (W i.val) (W j.val) (W k.val) ≠ 0 := by
  have he (l : Fin 10) : W l.val = sixConfig a h b c e f X l :=
    congrArg _ (Fin.ext (Nat.mod_eq_of_lt l.isLt))
  rw [he,he,he]
  exact sarea_ne_zero_of_min_pos ((by norm_num : (0:ℝ)<93/2000).trans_le p.clearance) i j k hij hjk hik

/-- A point on a supporting line cannot be strictly inside a triangle in its
closed half-plane when one vertex lies strictly on that side. -/
theorem outside_of_support {A B C Y I J : Point}
    (hy : sarea I J Y = 0) (ha : 0 < sarea I J A)
    (hb : 0 ≤ sarea I J B) (hc : 0 ≤ sarea I J C) :
    ¬ InTriangle Y A B C := by
  intro h
  have e := sarea_bary I J A B C Y
  rw [hy,zero_mul] at e
  linarith only [e,mul_pos ha h.2.1,mul_nonneg hb h.2.2.le,mul_nonneg hc h.1.le]

/-- If two inward tests of an excluded occupant hold, clearance makes the
third test strictly negative. -/
theorem negative_of_triangle_outside {A B C Y : Point}
    (hout : ¬ InTriangle Y A B C) (hn : sarea A B Y ≠ 0)
    (hb : 0 < sarea B C Y) (hc : 0 < sarea C A Y) :
    sarea A B Y < 0 :=
  lt_of_not_ge fun h => hout ⟨lt_of_le_of_ne h hn.symm,hb,hc⟩

/-- The anchor triangle EFH is too small for the two free points. -/
theorem Placement.efh_small (p : Placement a h b c e f X) :
    sarea (1,e) (f,1) (0,h) < 347/500 := by
  have he := (p.projected_bounds.offsets (1-e) (by simp [EightBoundary.cornerOffsets])).2
  have hcf : 0 ≤ 1-f := sub_nonneg.mpr
    (p.anchors.2.2.2.2.2.2.2.2.2.trans p.anchors.2.2.2.2.2.1.le)
  unfold sarea
  nlinarith only [he,mul_nonneg hcf (sub_nonneg.mpr p.anchors.2.2.2.2.2.2.2.1)]

/-- The anchor triangle AFH is too small for the two free points. -/
theorem Placement.afh_small (p : Placement a h b c e f X) :
    sarea (0,a) (f,1) (0,h) < 347/500 := by
  have hspan := (p.projected_bounds.spans (h-a) (by simp [EightBoundary.sideSpans])).2
  have hf := (p.projected_bounds.offsets (1-f) (by simp [EightBoundary.cornerOffsets])).1
  have hbound := mul_lt_mul_of_pos_left hspan
    (p.anchors.2.2.2.1.trans_le p.anchors.2.2.2.2.2.2.2.2.1)
  unfold sarea
  nlinarith only [hbound,hf]

theorem Placement.bce_small (p : Placement a h b c e f X) :
    sarea (b,0) (c,0) (1,e) < 347/500 := by
  have hspan := (p.projected_bounds.spans (c-b) (by simp [EightBoundary.sideSpans])).2
  have he := (p.projected_bounds.offsets (1-e) (by simp [EightBoundary.cornerOffsets])).1
  have hbound := mul_lt_mul_of_pos_left hspan (p.anchors.1.trans_le p.anchors.2.2.2.2.2.2.1)
  unfold sarea
  nlinarith only [hbound,he]

theorem Placement.cef_small (p : Placement a h b c e f X) :
    sarea (c,0) (1,e) (f,1) < 347/500 := by
  have hf := (p.projected_bounds.offsets (1-f) (by simp [EightBoundary.cornerOffsets])).2
  have h₀ : e ≤ 1 := p.anchors.2.2.2.2.2.2.2.1.trans p.anchors.2.2.1.le
  unfold sarea
  nlinarith only [hf,mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr p.anchors.2.2.2.2.2.2.2.2.2)]

theorem Placement.abr_small (p : Placement a h b c e f X) :
    sarea (0,a) (b,0) (X 2) < 347/500 := by
  have ha := (p.projected_bounds.offsets a (by simp [EightBoundary.cornerOffsets])).2
  have hw := (p.projected_bounds.offsets (X 2).2 (by simp [EightBoundary.cornerOffsets])).2
  have hr := p.anchors.2.2.2.2.1.trans p.right_orders.1
  have hb := p.anchors.2.2.2.1.le
  have hM : (0:ℝ) ≤ 31657/55000 := by norm_num
  unfold sarea
  nlinarith only [mul_le_mul_of_nonneg_right ha (sub_pos.mpr hr).le,
    mul_le_mul_of_nonneg_right hw hb,mul_le_mul_of_nonneg_left (p.square 2).2.1 hM]

theorem Placement.abs_small (p : Placement a h b c e f X) :
    sarea (0,a) (b,0) (X 3) < 347/500 := by
  have h := p.transposed.abr_small
  change sarea (0,b) (a,0) (transpose (X 3)) < 347/500 at h
  unfold transpose at h
  unfold sarea at h ⊢
  linarith only [h]

end Heilbronn.Ten.SixBoundary.OppositeCaps
