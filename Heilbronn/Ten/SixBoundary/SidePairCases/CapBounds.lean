module

public import Heilbronn.Ten.SixBoundary.SidePairCases.Setting

/-! Signed area and coordinate bounds on the closed exterior cap faces. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.SidePairCases

open Normalization

section
variable {a h b c e f : ℝ} {X : Fin 4 → Point} {m : Mode}

theorem Setting.bottom_signs (p : Setting a h b c e f X m) (i : Fin 4) :
    0 < sarea (0,a) (b,0) (X i) ∧ 0 < sarea (b,0) (c,0) (X i) ∧
      0 < sarea (0,h) (0,a) (X i) := by
  obtain ⟨hx,hy⟩ := free_span_clearance_closed p.anchors p.clearance i (p.square i)
  obtain ⟨ha,hah,hh,hb,hbc,hc,_,_,_,_⟩ := p.anchors
  have hAB := anchor_free_area_ge p.clearance 0 2 (by decide) (by decide) (by decide) i
  refine ⟨SevenBoundary.lowerCorner_pos ha (hah.trans hh) hb (hbc.trans hc)
    (p.square i).1 (p.square i).2.2.1 (by linarith only [hh]) (by linarith only [hc]) hx hy hAB,?_,?_⟩
  · unfold sarea
    linarith only [hy]
  · unfold sarea
    linarith only [hx]

/-- The right cap lies outside CF and HE, and strictly inside the three
other upper edges. -/
theorem right_signs {Y : Point} (hA : NAnchors a h b c e f) (hY : Y ∈ unitSquare)
    (hce : sarea (c,0) (1,e) Y < 0) :
    c < Y.1 ∧ Y.2 < e ∧ 0 < sarea (1,e) (f,1) Y ∧ 0 < sarea (f,1) (0,h) Y ∧
      sarea (0,h) (1,e) Y < 0 ∧ sarea (c,0) (f,1) Y < 0 ∧ 0 < sarea (0,h) (c,0) Y := by
  obtain ⟨_,hy',_⟩ := right_cap_coordinates_closed hA hY hce
  obtain ⟨ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc⟩ := hA
  have he := ha.trans_le hae
  have hf := hb.trans_le hbf
  have he1 := heh.trans_lt hh
  have hf1 := hfc.trans_lt hc
  have hxy : (1-c)*Y.2 < e*(Y.1-c) := by simpa [sarea] using hce
  have hx := sub_pos.mp (pos_of_mul_pos_right
    ((mul_nonneg (sub_nonneg.mpr hc.le) hY.2.2.1).trans_lt hxy) he.le)
  refine ⟨hx,hy',?_,?_,?_,?_,?_⟩
  all_goals unfold sarea
  · nlinarith only [mul_pos (sub_pos.mpr hf1) (sub_pos.mpr hy'),
      mul_nonneg (sub_nonneg.mpr he1.le) (sub_nonneg.mpr hY.2.1)]
  · nlinarith only [mul_pos hf (sub_pos.mpr (hy'.trans he1)),
      mul_pos (sub_pos.mpr hh) (sub_pos.mpr (hfc.trans_lt hx))]
  · nlinarith only [hy',mul_nonneg (sub_nonneg.mpr heh) (sub_nonneg.mpr hY.2.1)]
  · nlinarith only [hx,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfc) hY.2.2.1]
  · nlinarith only [mul_nonneg (hb.trans hbc).le hY.2.2.1,
      mul_pos (ha.trans hah) (sub_pos.mpr hx)]

theorem left_signs {Y : Point} (hA : NAnchors a h b c e f) (hY : Y ∈ unitSquare)
    (hfh : sarea (f,1) (0,h) Y < 0) :
    Y.1 < f ∧ h < Y.2 ∧ 0 < sarea (c,0) (1,e) Y ∧ 0 < sarea (1,e) (f,1) Y ∧
      0 < sarea (0,h) (1,e) Y ∧ 0 < sarea (c,0) (f,1) Y ∧ 0 < sarea (0,h) (c,0) Y := by
  have hv : Nine.SixBoundary.transpose Y ∈ unitSquare :=
    ⟨hY.2.2.1,hY.2.2.2,hY.1,hY.2.1⟩
  have hh : sarea (h,0) (1,f) (Nine.SixBoundary.transpose Y) < 0 := by
    unfold sarea Nine.SixBoundary.transpose at *
    linarith only [hfh]
  obtain ⟨hx,hy,hce,hef,hhe,hcf,hhc⟩ := right_signs (anchors_transpose hA) hv hh
  simp only [sarea,Nine.SixBoundary.transpose] at hx hy hce hef hhe hcf hhc ⊢
  exact ⟨hy,hx,by linarith only [hef],by linarith only [hce],
    by linarith only [hcf],by linarith only [hhe],by linarith only [hhc]⟩

theorem top_signs {Y : Point} (hA : NAnchors a h b c e f) (hY : Y ∈ unitSquare)
    (hef : sarea (1,e) (f,1) Y < 0) :
    f < Y.1 ∧ e < Y.2 ∧ 0 < sarea (c,0) (1,e) Y ∧ 0 < sarea (f,1) (0,h) Y ∧
      0 < sarea (0,h) (1,e) Y ∧ sarea (c,0) (f,1) Y < 0 ∧ 0 < sarea (0,h) (c,0) Y := by
  obtain ⟨ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc⟩ := hA
  have he := ha.trans_le hae
  have hf := hb.trans_le hbf
  have he1 := heh.trans_lt hh
  have hf1 := hfc.trans_lt hc
  have hh0 := ha.trans hah
  have hc0 := hb.trans hbc
  have gx : (1-f)*(1-Y.2) < (1-e)*(Y.1-f) := by unfold sarea at hef; linarith only [hef]
  have gy : (1-e)*(1-Y.1) < (1-f)*(Y.2-e) := by unfold sarea at hef; linarith only [hef]
  have hx := sub_pos.mp (pos_of_mul_pos_right
    ((mul_nonneg (sub_nonneg.mpr hf1.le) (sub_nonneg.mpr hY.2.2.2)).trans_lt gx)
    (sub_nonneg.mpr he1.le))
  have hy := sub_pos.mp (pos_of_mul_pos_right
    ((mul_nonneg (sub_nonneg.mpr he1.le) (sub_nonneg.mpr hY.2.1)).trans_lt gy)
    (sub_nonneg.mpr hf1.le))
  have he' : (h-e)*(1-f) ≤ 1-e := by
    nlinarith only [hh,mul_nonneg (sub_nonneg.mpr heh) hf.le]
  have hf' : (c-f)*(1-e) ≤ 1-f := by
    nlinarith only [hc,mul_nonneg (sub_nonneg.mpr hfc) he.le]
  have hh' : (h-e)*(1-Y.1) < Y.2-e := by
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hf1.le)
    nlinarith only [gy,mul_le_mul_of_nonneg_right he' (sub_nonneg.mpr hY.2.1)]
  have hc' : (c-f)*(1-Y.2) < Y.1-f := by
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr he1.le)
    nlinarith only [gx,mul_le_mul_of_nonneg_right hf' (sub_nonneg.mpr hY.2.2.2)]
  refine ⟨hx,hy,?_,?_,?_,?_,?_⟩
  all_goals unfold sarea
  · nlinarith only [mul_pos (sub_pos.mpr hc) (sub_pos.mpr hy),
      mul_nonneg he.le (sub_nonneg.mpr hY.2.1)]
  · nlinarith only [mul_pos (sub_pos.mpr hh) (sub_pos.mpr hx),
      mul_nonneg hf.le (sub_nonneg.mpr hY.2.2.2)]
  · linarith only [hh']
  · linarith only [hc']
  · have ha : 0 ≤ h-c*(h-e) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hc.le) (sub_nonneg.mpr heh),he]
    nlinarith only [mul_nonneg ha hY.1,mul_pos hc0 (sub_pos.mpr hh')]

/-- The four equivalent right-cap clearance bounds, at any proved cost. -/
theorem right_costs {Y : Point} {t : ℝ} (ht : 0 < t) (hA : NAnchors a h b c e f) (hY : Y ∈ unitSquare)
    (hc : t ≤ sarea (1,e) (c,0) Y) :
    t ≤ Y.1-c ∧ t ≤ e-Y.2 ∧ t ≤ e*(Y.1-c) ∧ t ≤ (1-c)*(e-Y.2) := by
  obtain ⟨ha,_,hh,hb,hbc,hc',hae,heh,_,_⟩ := hA
  have hp := hc
  unfold sarea at hp
  have hu := mul_nonneg (sub_nonneg.mpr hc'.le) hY.2.2.1
  have hv := mul_nonneg (ha.trans_le hae).le (sub_nonneg.mpr hY.2.1)
  have hx : t ≤ e*(Y.1-c) := by nlinarith only [hp,hu]
  have hy : t ≤ (1-c)*(e-Y.2) := by nlinarith only [hp,hv]
  have hdx : 0 ≤ Y.1-c :=
    (pos_of_mul_pos_right (ht.trans_le hx) (ha.trans_le hae).le).le
  have hdy : 0 ≤ e-Y.2 := (pos_of_mul_pos_right (ht.trans_le hy) (sub_nonneg.mpr hc'.le)).le
  refine ⟨?_,?_,hx,hy⟩
  · linarith only [hx.trans (mul_le_mul_of_nonneg_right (heh.trans hh.le) hdx)]
  · linarith only [hy.trans (mul_le_mul_of_nonneg_right (sub_le_self 1 (hb.trans hbc).le) hdy)]

theorem Setting.left_costs (p : Setting a h b c e f X .opposite) :
    93/1000 ≤ f-(X 3).1 ∧ 93/1000 ≤ (X 3).2-h ∧
      93/1000 ≤ (1-h)*(f-(X 3).1) ∧ 93/1000 ≤ f*((X 3).2-h) ∧
      4*(93/1000) ≤ f*(1-a) := by
  have hs := p.area_le 5 1 9 (by decide) (by decide) (by decide) p.outer
  change sarea (f,1) (0,h) (X 3) ≤ -(93 / 1000) at hs
  have hh : 93/1000 ≤ sarea (1,f) (h,0) (Nine.SixBoundary.transpose (X 3)) := by
    unfold sarea Nine.SixBoundary.transpose at *
    linarith only [hs]
  have sq : Nine.SixBoundary.transpose (X 3) ∈ unitSquare :=
    ⟨(p.square 3).2.2.1,(p.square 3).2.2.2,(p.square 3).1,(p.square 3).2.1⟩
  obtain ⟨hx,hy,hpx,hpy⟩ := right_costs (by norm_num) (anchors_transpose p.anchors) sq hh
  have hm : 93/2000 ≤ minTriangleArea (sixConfig b c a h f e (Nine.SixBoundary.transpose ∘ X)) := by
    rw [minTriangleArea_transpose]
    exact p.clearance
  have hs' : sarea (h,0) (1,f) (Nine.SixBoundary.transpose (X 3)) < 0 := by
    rw [sarea_swap₁₂]
    linarith only [hh]
  exact ⟨hy,hx,hpy,hpx,one_right_area_closed (anchors_transpose p.anchors) hm (i := 3) sq hs'⟩

theorem Setting.top_costs (p : Setting a h b c e f X .top) :
    93/1000 ≤ (X 3).1-f ∧ 93/1000 ≤ (X 3).2-e ∧
      93/1000 ≤ (1-e)*((X 3).1-f) ∧ 93/1000 ≤ (1-f)*((X 3).2-e) ∧
      93/1000 ≤ (1-e)*(1-f) := by
  obtain ⟨ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc⟩ := p.anchors
  have he := ha.trans_le hae
  have hf := hb.trans_le hbf
  have he1 := heh.trans_lt hh
  have hf1 := hfc.trans_lt hc
  have hs := p.area_le 4 5 9 (by decide) (by decide) (by decide) p.outer
  change sarea (1,e) (f,1) (X 3) ≤ -(93/1000) at hs
  unfold sarea at hs
  have hx : 93/1000 ≤ (1-e)*((X 3).1-f) := by
    nlinarith only [hs,mul_nonneg (sub_nonneg.mpr hf1.le) (sub_nonneg.mpr (p.square 3).2.2.2)]
  have hy : 93/1000 ≤ (1-f)*((X 3).2-e) := by
    nlinarith only [hs,mul_nonneg (sub_nonneg.mpr he1.le) (sub_nonneg.mpr (p.square 3).2.1)]
  obtain ⟨hx',hy',_,_,_,_,_⟩ := top_signs p.anchors (p.square 3) p.outer
  refine ⟨?_,?_,hx,hy,?_⟩
  · linarith only [hx.trans (mul_le_mul_of_nonneg_right (sub_le_self 1 he.le) (sub_nonneg.mpr hx'.le))]
  · linarith only [hy.trans (mul_le_mul_of_nonneg_right (sub_le_self 1 hf.le) (sub_nonneg.mpr hy'.le))]
  · exact hx.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (p.square 3).2.1 f)
      (sub_nonneg.mpr he1.le))

end

end Heilbronn.Ten.SixBoundary.SidePairCases
