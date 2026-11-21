module

public import Heilbronn.Ten.SixBoundary.TwoLowerCaps.Setting

/-! Coordinate clearance in the three closed-square exterior caps. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.TwoLowerCaps

open Normalization TwoLowerSide
open Nine.SixBoundary (transpose)

variable {a h b c e f : ℝ} {X : Fin 4 → Point} {m : Model}

theorem right_costs (p : LowerData a h b c e f X) (i : Fin 4)
    (hi : Cap.right.Outside h c e f (X i)) :
    93/1000 ≤ (X i).1-c ∧ 93/1000 ≤ e-(X i).2 ∧
      93/1000 ≤ e*((X i).1-c) ∧ 93/1000 ≤ (1-c)*(e-(X i).2) ∧
      4*(93/1000) ≤ e*(1-b) := by
  have hn := anchor_free_area_ge p.clearance 3 4 (by decide) (by decide) (by decide) i
  change 93/1000 ≤ |sarea (c,0) (1,e) (X i)| at hn
  change sarea (c,0) (1,e) (X i) < 0 at hi
  rw [abs_of_neg hi, ← sarea_swap₁₂] at hn
  obtain ⟨hx,hy,hpx,hpy⟩ := SidePairCases.right_costs (by norm_num) p.anchors (p.square i) hn
  exact ⟨hx,hy,hpx,hpy,one_right_area_closed p.anchors p.clearance (p.square i) hi⟩

theorem left_costs (p : LowerData a h b c e f X) (i : Fin 4)
    (hi : Cap.left.Outside h c e f (X i)) :
    93/1000 ≤ f-(X i).1 ∧ 93/1000 ≤ (X i).2-h ∧
      93/1000 ≤ (1-h)*(f-(X i).1) ∧ 93/1000 ≤ f*((X i).2-h) := by
  have hn := anchor_free_area_ge p.clearance 5 1 (by decide) (by decide) (by decide) i
  change 93/1000 ≤ |sarea (f,1) (0,h) (X i)| at hn
  change sarea (f,1) (0,h) (X i) < 0 at hi
  rw [abs_of_neg hi] at hn
  have hh : 93/1000 ≤ sarea (1,f) (h,0) (transpose (X i)) := by
    unfold sarea Nine.SixBoundary.transpose at *
    linarith only [hn]
  have hS : transpose (X i) ∈ unitSquare :=
    ⟨(p.square i).2.2.1,(p.square i).2.2.2,(p.square i).1,(p.square i).2.1⟩
  obtain ⟨hx,hy,hpx,hpy⟩ := SidePairCases.right_costs (by norm_num) (anchors_transpose p.anchors) hS hh
  exact ⟨hy,hx,hpy,hpx⟩

theorem top_costs_of_clearance {Y : Point} {t : ℝ} (hA : NAnchors a h b c e f)
    (hS : Y ∈ unitSquare) (hi : sarea (1,e) (f,1) Y < 0)
    (ht : t ≤ -sarea (1,e) (f,1) Y) :
    t ≤ Y.1-f ∧ t ≤ Y.2-e ∧
      t ≤ (1-e)*(Y.1-f) ∧ t ≤ (1-f)*(Y.2-e) := by
  have hA' := hA
  obtain ⟨ha,_,hh,hb,_,hc,hae,heh,hbf,hfc⟩ := hA
  have he := ha.trans_le hae
  have hf := hb.trans_le hbf
  have he1 := heh.trans_lt hh
  have hf1 := hfc.trans_lt hc
  unfold sarea at ht
  have hx : t ≤ (1-e)*(Y.1-f) := by
    nlinarith only [ht,mul_nonneg (sub_nonneg.mpr hf1.le) (sub_nonneg.mpr hS.2.2.2)]
  have hy : t ≤ (1-f)*(Y.2-e) := by
    nlinarith only [ht,mul_nonneg (sub_nonneg.mpr he1.le) (sub_nonneg.mpr hS.2.1)]
  obtain ⟨hx',hy',_,_,_,_,_⟩ := SidePairCases.top_signs hA' hS hi
  refine ⟨?_,?_,hx,hy⟩
  · linarith only [hx.trans (mul_le_mul_of_nonneg_right (sub_le_self 1 he.le) (sub_nonneg.mpr hx'.le))]
  · linarith only [hy.trans (mul_le_mul_of_nonneg_right (sub_le_self 1 hf.le) (sub_nonneg.mpr hy'.le))]
theorem top_costs (p : LowerData a h b c e f X) (i : Fin 4)
    (hi : Cap.top.Outside h c e f (X i)) :
    93/1000 ≤ (X i).1-f ∧ 93/1000 ≤ (X i).2-e ∧
      93/1000 ≤ (1-e)*((X i).1-f) ∧ 93/1000 ≤ (1-f)*((X i).2-e) := by
  have hs := anchor_free_area_ge p.clearance 4 5 (by decide) (by decide) (by decide) i
  change 93/1000 ≤ |sarea (1,e) (f,1) (X i)| at hs
  change sarea (1,e) (f,1) (X i) < 0 at hi
  rw [abs_of_neg hi] at hs
  exact top_costs_of_clearance p.anchors (p.square i) hi hs


end Heilbronn.Ten.SixBoundary.TwoLowerCaps
