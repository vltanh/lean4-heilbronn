module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.LongCaps.Setting

/-! The paired-ear products and the rational upper bound on either ear. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.LongCaps

open SameUpperCap (capHull)

local notation "s" => (93/1000 : ℝ)

private theorem paired_tight {p q r t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (h₁ : s ≤ p*q) (h₂ : s ≤ r*t) (hΔ : (p+r)*(q+t) ≤ 1) :
    p*q+r*t+2*s ≤ (p+r)*(q+t) ∧ p*q ≤ 121/250 ∧ r*t ≤ 121/250 := by
  have hcross : 0 ≤ p*t+r*q := add_nonneg (mul_nonneg hp ht) (mul_nonneg hr hq)
  have hprod : s*s ≤ (p*q)*(r*t) :=
    mul_le_mul h₁ h₂ (by norm_num) (mul_nonneg hp hq)
  have hcost : 2*s ≤ p*t+r*q := by
    apply le_of_sq_le_sq _ hcross
    nlinarith only [sq_nonneg (p*t-r*q),hprod]
  have cap {x y : ℝ} (hY : s ≤ y) (he : x+y+(p*t+r*q) ≤ 1)
      (hm : x*y = p*q*(r*t)) : x ≤ 121/250 := by
    by_contra! h
    have hbound : p*t+r*q ≤ 1-121/250-s := by linarith only [he,hY,h]
    have hsq := pow_le_pow_left₀ hcross hbound 2
    have hxy := mul_le_mul h.le hY (by norm_num : 0 ≤ s)
      (show 0 ≤ x by linarith only [h])
    nlinarith only [hsq,hxy,hm,sq_nonneg (p*t-r*q)]
  have he : p*q+r*t+(p*t+r*q) ≤ 1 := by linarith only [hΔ]
  exact ⟨by linarith only [hcost],cap h₂ he rfl,
    cap h₁ (by linarith only [he]) (by ring)⟩

structure PairMetrics (a h b c d e f : ℝ) (G : Point) : Prop where
  lower_left : sarea (0,a) (b,0) (c,0)+sarea (0,a) (b,0) (0,h)+2*s ≤ h*c
  lower_right : sarea (b,0) (c,0) (1,d)+sarea (c,0) (1,d) (1,e)+2*s ≤ e*(1-b)
  upper_left : (f-G.1)*(sarea (0,a) G (0,h)+sarea (f,1) G (0,h)+2*s) ≤
    f*f*(G.2-a)-f*G.1*(1-a)
  abc : sarea (0,a) (b,0) (c,0) ≤ 121/250
  abh : sarea (0,a) (b,0) (0,h) ≤ 121/250
  bcd : sarea (b,0) (c,0) (1,d) ≤ 121/250
  agh : sarea (0,a) G (0,h) ≤ 121/250
  cde : sarea (c,0) (1,d) (1,e) ≤ 121/250
  fgh : sarea (f,1) G (0,h) ≤ 121/250

theorem paired_costs {a h b c d e f : ℝ} {G O P : Point} (S : Setting a h b c d e f G O P) :
    PairMetrics a h b c d e f G := by
  obtain ⟨⟨ha,hah,hh,hb,hbc,hc,hd,hde,he,hbf,hfc⟩,_,_⟩ := S.anchors
  let V := capHull a h b c d e f G
  have hABC := S.hull_area 0 1 2 (by decide) (by decide)
  have hABH := S.hull_area 0 1 7 (by decide) (by decide)
  have hBCD := S.hull_area 1 2 3 (by decide) (by decide)
  have hCDE := S.hull_area 2 3 4 (by decide) (by decide)
  have hAGH := S.hull_area 0 6 7 (by decide) (by decide)
  have hFGH := S.hull_area 5 6 7 (by decide) (by decide)
  obtain ⟨z₀,hg,hz,hz₁,hfg⟩ := upper_support_height S
  have ea : sarea (V 0) (V 1) (V 2) = a*(c-b) := by simp [V,capHull,sarea]; ring
  have eb : sarea (V 0) (V 1) (V 7) = (h-a)*b := by simp [V,capHull,sarea]; ring
  have ec : sarea (V 1) (V 2) (V 3) = d*(c-b) := by simp [V,capHull,sarea]; ring
  have ed : sarea (V 2) (V 3) (V 4) = (e-d)*(1-c) := by simp [V,capHull,sarea]; ring
  have ee : sarea (V 0) (V 6) (V 7) = (h-a)*G.1 := by simp [V,capHull,sarea]; ring
  have ef : sarea (V 5) (V 6) (V 7) = (z₀-h)*(f-G.1) := by simpa [V,capHull,mul_comm] using hfg
  rw [ea] at hABC
  rw [eb] at hABH
  rw [ec] at hBCD
  rw [ed] at hCDE
  rw [ee] at hAGH
  rw [ef] at hFGH
  have hL : (a+(h-a))*((c-b)+b) ≤ 1 := by
    have hp := mul_le_mul hh.le hc.le (hb.trans hbc).le (by norm_num : (0:ℝ) ≤ 1)
    linarith only [hp]
  have hR : (d+(e-d))*((c-b)+(1-c)) ≤ 1 := by
    have hp := mul_le_mul he.le (show 1-b≤1 by linarith only [hb])
      (sub_nonneg.mpr (hbc.trans hc).le) (by norm_num : (0:ℝ) ≤ 1)
    linarith only [hp]
  have hU : ((h-a)+(z₀-h))*(G.1+(f-G.1)) ≤ 1 := by
    have hp := mul_le_mul (show z₀-a≤1 by linarith only [ha,hz₁]) (hfc.trans hc.le)
      (hb.le.trans hbf) (by norm_num : (0:ℝ) ≤ 1)
    linarith only [hp]
  obtain ⟨hL,hABC',hABH'⟩ := paired_tight ha.le (sub_nonneg.mpr hbc.le) (sub_nonneg.mpr hah.le)
    hb.le hABC hABH hL
  obtain ⟨hR,hBCD',hR'⟩ := paired_tight hd.le (sub_nonneg.mpr hbc.le) (sub_nonneg.mpr hde.le)
    (sub_nonneg.mpr hc.le) hBCD hCDE hR
  obtain ⟨hU,hG',hF'⟩ := paired_tight (sub_nonneg.mpr hah.le) S.G_open.1.le
    (sub_nonneg.mpr hz.le) (sub_nonneg.mpr hg.le) hAGH hFGH hU
  have hSUP : ((h-a)+(z₀-h))*(G.1+(f-G.1))*(f-G.1) = f*f*(G.2-a)-f*G.1*(1-a) := by
    have hEq : (f-G.1)*z₀ = f*G.2-G.1 := by unfold sarea at hfg; linarith only [hfg]
    calc
      _ = f*((f-G.1)*z₀)-f*a*(f-G.1) := by ring
      _ = _ := by rw [hEq]; ring
  constructor
  · change sarea (V 0) (V 1) (V 2)+sarea (V 0) (V 1) (V 7)+2*s ≤ h*c
    rw [ea,eb]
    linarith only [hL]
  · change sarea (V 1) (V 2) (V 3)+sarea (V 2) (V 3) (V 4)+2*s ≤ e*(1-b)
    rw [ec,ed]
    linarith only [hR]
  · change (f-G.1)*(sarea (V 0) (V 6) (V 7)+sarea (V 5) (V 6) (V 7)+2*s) ≤ _
    rw [ee,ef,← hSUP]
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hU (sub_nonneg.mpr hg.le)
  · change sarea (V 0) (V 1) (V 2) ≤ _
    rwa [ea]
  · change sarea (V 0) (V 1) (V 7) ≤ _
    rwa [eb]
  · change sarea (V 1) (V 2) (V 3) ≤ _
    rwa [ec]
  · change sarea (V 0) (V 6) (V 7) ≤ _
    rwa [ee]
  · change sarea (V 2) (V 3) (V 4) ≤ _
    rwa [ed]
  · change sarea (V 5) (V 6) (V 7) ≤ _
    rwa [ef]

end Heilbronn.Ten.SevenBoundary.SingleExterior.LongCaps
