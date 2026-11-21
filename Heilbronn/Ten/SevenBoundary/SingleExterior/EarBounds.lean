module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.LineCatalogue

/-! The area bound for every consecutive triangle in the actual octagon. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior

open SameUpperCap (capHull)
local notation "s" => (93 / 1000 : ℝ)

/-- Two opposite ears in one virtual triangle cost at least four times the
threshold together with the space between them. Each ear has area at most
`1-4s` if the container has doubled area at most one. -/
theorem paired_ears {p q r t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (h₁ : s ≤ p*q) (h₂ : s ≤ r*t) (hΔ : (p+r)*(q+t) ≤ 1) :
    4*s ≤ (p+r)*(q+t) ∧ p*q ≤ 1-4*s ∧ r*t ≤ 1-4*s := by
  have hcross : 0 ≤ p*t+r*q := add_nonneg (mul_nonneg hp ht) (mul_nonneg hr hq)
  have hprod : s*s ≤ (p*q)*(r*t) :=
    mul_le_mul h₁ h₂ (by norm_num) (mul_nonneg hp hq)
  have hcost : 2*s ≤ p*t+r*q := by
    apply le_of_sq_le_sq _ hcross
    nlinarith only [sq_nonneg (p*t-r*q),hprod]
  have hcap₁ : p*q ≤ 1-4*s := by
    by_contra! hbad
    have hbound : p*t+r*q ≤ 3*s := by linarith only [hbad,hΔ,h₂]
    have hsq := pow_le_pow_left₀ hcross hbound 2
    have hstrong := mul_le_mul hbad.le h₂ (by norm_num : 0 ≤ s) (mul_nonneg hp hq)
    nlinarith only [hsq,hstrong,sq_nonneg (p*t-r*q)]
  have hcap₂ : r*t ≤ 1-4*s := by
    by_contra! hbad
    have hbound : p*t+r*q ≤ 3*s := by linarith only [hbad,hΔ,h₁]
    have hsq := pow_le_pow_left₀ hcross hbound 2
    have hstrong := mul_le_mul h₁ hbad.le (by norm_num : 0 ≤ 1-4*s) (mul_nonneg hp hq)
    nlinarith only [hsq,hstrong,sq_nonneg (p*t-r*q)]
  exact ⟨by linarith only [hcost,h₁,h₂],hcap₁,hcap₂⟩

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "V" => capHull a h b c d e f G
local notation "Q" => sevenConfig a h b c d e f G O P

theorem Setting.hull_area (S : Setting a h b c d e f G O P) (i j k : Fin 8)
    (hij : i < j) (hjk : j < k) : s ≤ sarea (V i) (V j) (V k) := by
  have hs := sarea_ge_of_le_min_of_pos (by norm_num) (threshold_lt_Astar.le.trans S.clearance)
    (hullIndex i) (hullIndex j) (hullIndex k)
    (by rw [← hullIndex_spec,← hullIndex_spec,← hullIndex_spec]; exact S.hull_convex i j k hij hjk)
    (hullIndex_injective.ne hij.ne) (hullIndex_injective.ne hjk.ne) (hullIndex_injective.ne (hij.trans hjk).ne)
  rw [← hullIndex_spec,← hullIndex_spec,← hullIndex_spec] at hs
  linarith only [hs]

theorem upper_support_height (S : Setting a h b c d e f G O P) :
    ∃ z₀, G.1 < f ∧ h < z₀ ∧ z₀ < 1 ∧ sarea (f,1) G (0,h) = (f-G.1)*(z₀-h) := by
  obtain ⟨⟨_,_,hh,hb,_,_,_,_,_,hbf,_⟩,_,_⟩ := S.anchors
  have hf := hb.trans_le hbf
  have hG := S.exterior.1
  change 0 < sarea (0,h) (f,1) G at hG
  have hD : 0 < f-G.1 := by
    apply pos_of_mul_pos_right _ (sub_nonneg.mpr hh.le)
    unfold sarea at hG
    nlinarith only [hG,mul_pos hf (sub_pos.mpr S.G_open.2.2.2)]
  let z₀ := (f*G.2-G.1)/(f-G.1)
  have hz : h < z₀ := (lt_div_iff₀ hD).2 (by unfold sarea at hG; nlinarith only [hG])
  have hz₁ : z₀ < 1 := (div_lt_iff₀ hD).2 (by linarith only [mul_pos hf (sub_pos.mpr S.G_open.2.2.2)])
  refine ⟨z₀,sub_pos.mp hD,hz,hz₁,?_⟩
  unfold z₀ sarea
  field_simp [hD.ne']
  ring

/-- The three paired-ear costs and the upper bound on every actual octagon ear. -/
theorem Setting.ear_metrics (S : Setting a h b c d e f G O P) :
    4*s ≤ h*c ∧ 4*s ≤ e*(1-b) ∧ 4*s ≤ f*(1-a) ∧
    ∀ i : Fin 8, sarea (V i) (V (i+1)) (V (i+2)) ≤ 1-4*s := by
  obtain ⟨⟨ha,hah,hh,hb,hbc,hc,hd,hde,he,hbf,hfc⟩,_,_⟩ := S.anchors
  have hf := hb.trans_le hbf
  have hf₁ := hfc.trans_lt hc
  have hABC := S.hull_area 0 1 2 (by decide) (by decide)
  have hABH := S.hull_area 0 1 7 (by decide) (by decide)
  have hBCD := S.hull_area 1 2 3 (by decide) (by decide)
  have hCDE := S.hull_area 2 3 4 (by decide) (by decide)
  have hAGH := S.hull_area 0 6 7 (by decide) (by decide)
  have hFGH := S.hull_area 5 6 7 (by decide) (by decide)
  have eq₁ : sarea (V 0) (V 1) (V 2) = a*(c-b) := by simp [capHull,sarea]; ring
  have eq₂ : sarea (V 0) (V 1) (V 7) = (h-a)*b := by simp [capHull,sarea]; ring
  have eq₃ : sarea (V 1) (V 2) (V 3) = d*(c-b) := by simp [capHull,sarea]; ring
  have eq₄ : sarea (V 2) (V 3) (V 4) = (e-d)*(1-c) := by simp [capHull,sarea]; ring
  have eq₅ : sarea (V 0) (V 6) (V 7) = (h-a)*G.1 := by simp [capHull,sarea]; ring
  obtain ⟨z₀,hg,hz,hz₁,hfg⟩ := upper_support_height S
  have eq₆ : sarea (V 5) (V 6) (V 7) = (z₀-h)*(f-G.1) := by simpa [capHull,mul_comm] using hfg
  rw [eq₁] at hABC
  rw [eq₂] at hABH
  rw [eq₃] at hBCD
  rw [eq₄] at hCDE
  rw [eq₅] at hAGH
  rw [eq₆] at hFGH
  have leftBound : (a+(h-a))*((c-b)+b) ≤ 1 := by
    simpa using mul_le_mul hh.le hc.le (hb.trans hbc).le zero_le_one
  have rightBound : (d+(e-d))*((c-b)+(1-c)) ≤ 1 := by
    have hm : e*(1-b) ≤ 1 := by
      simpa using mul_le_mul he.le (show 1-b ≤ 1 by linarith only [hb])
        (sub_nonneg.mpr (hbc.trans hc).le) zero_le_one
    linarith only [hm]
  have upperBound : ((h-a)+(z₀-h))*(G.1+(f-G.1)) ≤ 1 := by
    have hm : (z₀-a)*f ≤ 1 := by
      simpa using mul_le_mul (show z₀-a ≤ 1 by linarith only [ha,hz₁]) hf₁.le hf.le zero_le_one
    linarith only [hm]
  obtain ⟨hLeft,eABC,eABH⟩ := paired_ears ha.le (sub_nonneg.mpr hbc.le) (sub_nonneg.mpr hah.le) hb.le
    hABC hABH leftBound
  obtain ⟨hRight,eBCD,eCDE⟩ := paired_ears hd.le (sub_nonneg.mpr hbc.le) (sub_nonneg.mpr hde.le)
    (sub_nonneg.mpr hc.le) hBCD hCDE rightBound
  obtain ⟨hUpper,eAGH,eFGH⟩ := paired_ears (sub_nonneg.mpr hah.le) S.G_open.1.le (sub_nonneg.mpr hz.le)
    (sub_nonneg.mpr hg.le) hAGH hFGH upperBound
  have hh₄ : 4*s ≤ h := by
    nlinarith only [hLeft,mul_nonneg (ha.trans hah).le (sub_nonneg.mpr hc.le)]
  have he₄ : 4*s ≤ e := by
    nlinarith only [hRight,mul_nonneg (hd.trans hde).le hb.le]
  have hf₄ : 4*s ≤ f := by
    nlinarith only [hUpper,mul_nonneg hf.le (show 0 ≤ 1-z₀+a by linarith only [hz₁,ha])]
  have hDEF : sarea (V 3) (V 4) (V 5) ≤ 1-4*s := by
    simp [capHull,sarea]
    nlinarith only [hf₄,mul_nonneg (sub_nonneg.mpr hf₁.le) (show 0 ≤ 1-e+d by linarith only [he,hd])]
  have hEFG : sarea (V 4) (V 5) (V 6) ≤ 1-4*s := by
    have hup : h < G.2 := by
      have hg0 := S.exterior.1
      unfold sarea at hg0
      have hp : 0 < f*(G.2-h) := by
        linarith only [hg0,mul_nonneg S.G_open.1.le (sub_nonneg.mpr hh.le)]
      exact sub_pos.mp (pos_of_mul_pos_right hp hf.le)
    simp [capHull,sarea]
    nlinarith only [mul_nonneg S.G_open.1.le (sub_nonneg.mpr he.le),
      mul_nonneg (sub_nonneg.mpr hf₁.le) (sub_nonneg.mpr hup.le),
      mul_le_mul_of_nonneg_left (show 1-h ≤ 1-4*s by linarith only [hh₄]) (sub_nonneg.mpr hf₁.le),
      mul_le_mul_of_nonneg_left (show 1-e ≤ 1-4*s by linarith only [he₄]) hf.le]
  refine ⟨by linarith only [hLeft],by linarith only [hRight],
    by nlinarith only [hUpper,mul_nonneg hf.le (sub_nonneg.mpr hz₁.le)],?_⟩
  intro i
  fin_cases i
  · change sarea (V 0) (V 1) (V 2) ≤ 1-4*s
    rw [eq₁]
    exact eABC
  · change sarea (V 1) (V 2) (V 3) ≤ 1-4*s
    rw [eq₃]
    exact eBCD
  · change sarea (V 2) (V 3) (V 4) ≤ 1-4*s
    rw [eq₄]
    exact eCDE
  · exact hDEF
  · exact hEFG
  · change sarea (V 5) (V 6) (V 7) ≤ 1-4*s
    rw [eq₆]
    exact eFGH
  · change sarea (V 6) (V 7) (V 0) ≤ 1-4*s
    rw [sarea_cycle,eq₅]
    exact eAGH
  · change sarea (V 7) (V 0) (V 1) ≤ 1-4*s
    rw [sarea_cycle (V 1) (V 7) (V 0),sarea_cycle (V 0) (V 1) (V 7),eq₂]
    exact eABH

/-- All eight actual octagon ears have doubled area at most `1-4s`. -/
theorem Setting.ear_bounds (S : Setting a h b c d e f G O P) :
    ∀ i : Fin 8, sarea (V i) (V (i+1)) (V (i+2)) ≤ 1-4*s :=
  S.ear_metrics.2.2.2

end
end Heilbronn.Ten.SevenBoundary.SingleExterior
