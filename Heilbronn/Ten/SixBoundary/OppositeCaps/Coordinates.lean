module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.Catalogue

/-! The common physical box and the cap-depth factors for the opposite-side placements. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps

open EightBoundary
open Nine.SixBoundaryTwoSideUpper (octagonXY)
open Nine.RadialCatalogue (InPolygon)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "R" => X 2
local notation "S" => X 3
local notation "s" => (93/1000 : ℝ)
local notation "ℓ" => (31/251 : ℝ)
local notation "M" => (31657/55000 : ℝ)

/-- Both actual cap ears retain the full doubled clearance. -/
theorem Placement.cap_ear_floors (p : Placement a h b c e f X) :
    s ≤ e*(R.1-c)-(1-c)*R.2 ∧ s ≤ f*(S.2-h)-(1-h)*S.1 := by
  have ha := anchor_free_area_ge p.clearance 3 4 (by decide) (by decide) (by decide) 2
  have hb := anchor_free_area_ge p.clearance 5 1 (by decide) (by decide) (by decide) 3
  change s ≤ |sarea (c,0) (1,e) R| at ha
  change s ≤ |sarea (f,1) (0,h) S| at hb
  rw [abs_of_neg p.rightR] at ha
  rw [abs_of_neg p.leftS] at hb
  unfold sarea at ha hb
  exact ⟨by nlinarith only [ha],by nlinarith only [hb]⟩

theorem Placement.radial_floors (p : Placement a h b c e f X) :
    23343/44000 ≤ R.1 ∧ 23343/44000 ≤ S.2 := by
  have B := p.projected_bounds
  have hc := B.offsets (1-c) (by simp [cornerOffsets])
  have hh := B.offsets (1-h) (by simp [cornerOffsets])
  have he := B.offsets (1-e) (by simp [cornerOffsets])
  have hf := B.offsets (1-f) (by simp [cornerOffsets])
  obtain ⟨hr,hw,_⟩ := p.right_orders
  obtain ⟨hj,_,hk⟩ := p.left_orders
  obtain ⟨hR,hS⟩ := p.cap_ear_floors
  constructor
  · nlinarith only [hR,mul_nonneg (sub_pos.mpr p.anchors.2.2.2.2.2.1).le hw.le,
      mul_nonneg (show 0 ≤ (1-ℓ)-e by linarith only [he.1]) (sub_pos.mpr hr).le,
      mul_nonneg (by norm_num : (0:ℝ)≤1-ℓ) (show 0 ≤ c-(1-M) by linarith only [hc.2])]
  · nlinarith only [hS,mul_nonneg (sub_pos.mpr p.anchors.2.2.1).le hj.le,
      mul_nonneg (show 0 ≤ (1-ℓ)-f by linarith only [hf.1]) (sub_pos.mpr hk).le,
      mul_nonneg (by norm_num : (0:ℝ)≤1-ℓ) (show 0 ≤ h-(1-M) by linarith only [hh.2])]

private theorem small_span {m v : ℝ} (hm : m < 753/1000) (hv : 0 ≤ v) (hs : s ≤ m*v) :
    ℓ < v := by
  rcases hv.eq_or_lt with rfl | hv
  · norm_num at hs
  · linarith only [hs,mul_lt_mul_of_pos_right hm hv]

private theorem Placement.edge_floor (p : Placement a h b c e f X) (i : Fin 8)
    (j : Fin 2) (hj : InPolygon V (X ⟨j,by omega⟩)) :
    s ≤ sarea (V i) (V (i+1)) (X ⟨j,by omega⟩) := by
  have ht : ∀ (k : Fin 2) (l : Fin 8), vertexIndex l ≠ freeIndex ⟨k,by omega⟩ := by decide +kernel
  have hp := hj i
  rw [finRotate_apply] at hp
  have hs := two_le_abs (area_of_le_min p.clearance (vertexIndex i) (vertexIndex (i+1))
    (freeIndex ⟨j,by omega⟩) (by fin_cases i <;> decide) (ht j (i+1)) (ht j i))
  simp only [vertexIndex_apply,sixConfig_freeIndex,abs_of_pos hp] at hs
  linarith only [hs]

/-- An interior point is separated from all four square sides by the projected ear bound. -/
theorem Placement.interior_box (p : Placement a h b c e f X) (j : Fin 2)
    (hj : InPolygon V (X ⟨j,by omega⟩)) :
    let P := X (⟨j,by omega⟩ : Fin 4)
    ℓ < P.1 ∧ P.1 < 1-ℓ ∧ ℓ < P.2 ∧ P.2 < 1-ℓ := by
  let k := (⟨j,by omega⟩ : Fin 4)
  let P := X k
  have B := p.projected_bounds
  have h₁ := (B.spans (h-a) (by simp [sideSpans])).2
  have h₂ := (B.spans (c-b) (by simp [sideSpans])).2
  have h₃ := (B.spans (e-R.2) (by simp [sideSpans])).2
  have h₄ := (B.spans (f-S.1) (by simp [sideSpans])).2
  have he := (B.offsets (1-e) (by simp [cornerOffsets])).2
  have hf := (B.offsets (1-f) (by simp [cornerOffsets])).2
  obtain ⟨hx,hy⟩ := free_span_clearance_closed p.anchors p.clearance k (p.square k)
  have hR : s ≤ sarea R (1,e) P := p.edge_floor 3 j hj
  have hE : s ≤ sarea (1,e) (f,1) P := p.edge_floor 4 j hj
  have hS : s ≤ sarea (f,1) S P := p.edge_floor 5 j hj
  change ℓ < P.1 ∧ P.1 < 1-ℓ ∧ ℓ < P.2 ∧ P.2 < 1-ℓ
  refine ⟨small_span h₁ (p.square k).1 hx,?_,small_span h₂ (p.square k).2.2.1 hy,?_⟩
  · have hc : ℓ < 1-P.1 := by
      rcases le_total P.2 e with hP | hP
      · apply small_span h₃ (sub_nonneg.mpr (p.square k).2.1)
        unfold sarea at hR
        nlinarith only [hR,mul_nonneg (sub_nonneg.mpr (p.square 2).2.1) (sub_nonneg.mpr hP)]
      · apply small_span (show 1-e < 753/1000 by linarith only [he]) (sub_nonneg.mpr (p.square k).2.1)
        unfold sarea at hE
        nlinarith only [hE,mul_nonneg (sub_pos.mpr (p.anchors.2.2.2.2.2.2.2.2.2.trans_lt
          p.anchors.2.2.2.2.2.1)).le (sub_nonneg.mpr hP)]
    linarith only [hc]
  · have hc : ℓ < 1-P.2 := by
      rcases le_total P.1 f with hP | hP
      · apply small_span h₄ (sub_nonneg.mpr (p.square k).2.2.2)
        unfold sarea at hS
        nlinarith only [hS,mul_nonneg (sub_nonneg.mpr (p.square 3).2.2.2) (sub_nonneg.mpr hP)]
      · apply small_span (show 1-f < 753/1000 by linarith only [hf]) (sub_nonneg.mpr (p.square k).2.2.2)
        unfold sarea at hE
        nlinarith only [hE,mul_nonneg (sub_pos.mpr (p.anchors.2.2.2.2.2.2.2.1.trans_lt
          p.anchors.2.2.1)).le (sub_nonneg.mpr hP)]
    linarith only [hc]

private theorem cap_depth {u l x y z : ℝ} (hu : 0 ≤ u-l) (hx : u < x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hz : y < z) (h₀ : s ≤ (u-l)*y)
    (h₁ : s ≤ z*(x-u)-(1-u)*y) :
    4*s+(1-x)*y ≤ z*(x-l) := by
  let A := (u-l)*(z-y)
  let B := (x-u)*y
  have ha : 0 ≤ A := mul_nonneg hu (sub_pos.mpr hz).le
  have hb : 0 ≤ B := mul_nonneg (sub_pos.mpr hx).le hy
  have h₂ : s+(1-x)*y ≤ (x-u)*(z-y) := by nlinarith only [h₁]
  have hp : s ≤ (x-u)*(z-y) := by
    nlinarith only [h₂,mul_nonneg (sub_nonneg.mpr hx') hy]
  have hprod : s*s ≤ A*B := by
    have hmul := mul_le_mul h₀ hp (by norm_num : (0:ℝ)≤s) ((by norm_num : (0:ℝ)≤s).trans h₀)
    dsimp [A,B]
    nlinarith only [hmul]
  have hsum : (2*s)^2 ≤ (A+B)^2 := by nlinarith only [hprod,sq_nonneg (A-B)]
  have hsum' := le_of_pow_le_pow_left₀ (by decide) (add_nonneg ha hb) hsum
  dsimp [A,B] at hsum'
  nlinarith only [h₂,h₀,hsum']

/-- The cap budget retains the distance of the actual occupant from the square side. -/
theorem Placement.depth_factors (p : Placement a h b c e f X) :
    4*s+(1-R.1)*R.2 ≤ e*(R.1-b) ∧ 4*s+(1-S.2)*S.1 ≤ f*(S.2-a) := by
  obtain ⟨hr,hw,hwe⟩ := p.right_orders
  obtain ⟨hj,hjf,hk⟩ := p.left_orders
  obtain ⟨hR,hS⟩ := p.cap_ear_floors
  have hsR := (free_span_clearance_closed p.anchors p.clearance 2 (p.square 2)).2
  have hsS := (free_span_clearance_closed p.anchors p.clearance 3 (p.square 3)).1
  exact ⟨cap_depth (sub_pos.mpr p.anchors.2.2.2.2.1).le hr (p.square 2).2.1 hw.le hwe hsR hR,
    cap_depth (sub_pos.mpr p.anchors.2.1).le hk (p.square 3).2.2.2 hj.le hjf hsS hS⟩

theorem Placement.radial_depth (p : Placement a h b c e f X) :
    1-R.1 ≤ sarea R (1,e) (f,1)-sarea (c,0) R (1,e) ∧
      1-S.2 ≤ sarea (1,e) (f,1) S-sarea (f,1) S (0,h) := by
  constructor
  · unfold sarea
    nlinarith only [mul_nonneg (sub_nonneg.mpr p.anchors.2.2.2.2.2.2.2.2.2)
      (sub_pos.mpr p.right_orders.2.2).le]
  · unfold sarea
    nlinarith only [mul_nonneg (sub_nonneg.mpr p.anchors.2.2.2.2.2.2.2.1)
      (sub_pos.mpr p.left_orders.2.1).le]

end Heilbronn.Ten.SixBoundary.OppositeCaps
