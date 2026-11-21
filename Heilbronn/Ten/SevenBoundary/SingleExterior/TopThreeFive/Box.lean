module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive.Frame
public import Heilbronn.Ten.Hulls.ThresholdCosts

/-! The common box and the narrower box in the AGO-positive row. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive

open Cover
open EightBoundary (lineWord)
open SameUpperCap (capHull)

local notation "s" => (93/1000 : ℝ)

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "z" => (coordinates a h b c d e f G O P)
local notation "W" => (realPoint z)
local notation "V" => (capHull a h b c d e f G)

private theorem abscissa (S : Setting a h b c d e f G O P) :
    s ≤ (h-a)*O.1 ∧ s ≤ (h-a)*P.1 := by
  have ho : OrientHolds false (sarea (W 0) (W 7) (W 8)) := by
    change sarea (0,a) (0,h) O < 0
    have hp := mul_pos (sub_pos.mpr S.anchors.1.2.1) S.O_open.1
    unfold sarea
    linarith only [hp]
  have hp : OrientHolds false (sarea (W 0) (W 7) (W 9)) := by
    change sarea (0,a) (0,h) P < 0
    have hm := mul_pos (sub_pos.mpr S.anchors.1.2.1) S.P_open.1
    unfold sarea
    linarith only [hm]
  have hO := actual_area S (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ho
  have hP := actual_area S (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp
  change s ≤ -sarea (0,a) (0,h) O at hO
  change s ≤ -sarea (0,a) (0,h) P at hP
  unfold sarea at hO hP
  exact ⟨by linarith only [hO],by linarith only [hP]⟩

private theorem ordinate_upper (S : Setting a h b c d e f G O P)
    {T : Point} (hF : s ≤ sarea (f,1) (0,h) T)
    (hE : s ≤ sarea (1,e) (f,1) T) : T.2 ≤ 1-s := by
  obtain ⟨⟨ha,hah,hh,hb,_,hc,hd,hde,he,hbf,hfc⟩,_,_⟩ := S.anchors
  have hf := hb.trans_le hbf
  have hf₁ := hfc.trans_lt hc
  let L := (1-f)*(1-h)+f*(1-e)
  have hv : 0 < L := by
    exact add_pos (mul_pos (sub_pos.mpr hf₁) (sub_pos.mpr hh)) (mul_pos hf (sub_pos.mpr he))
  have hsum : L ≤ (1-e)+(1-h) := by
    dsimp [L]
    nlinarith only [mul_nonneg hf.le (sub_nonneg.mpr hh.le),
      mul_nonneg (sub_nonneg.mpr hf₁.le) (sub_nonneg.mpr he.le)]
  have hprod := add_le_add (mul_le_mul_of_nonneg_left hF (sub_nonneg.mpr he.le))
    (mul_le_mul_of_nonneg_left hE (sub_nonneg.mpr hh.le))
  have heq : (1-e)*sarea (f,1) (0,h) T+(1-h)*sarea (1,e) (f,1) T = L*(1-T.2) := by
    unfold L sarea
    ring
  rw [heq] at hprod
  have hl : L*s ≤ L*(1-T.2) := by
    nlinarith only [hprod,mul_le_mul_of_nonneg_right hsum (by norm_num : 0 ≤ s)]
  linarith only [le_of_mul_le_mul_left hl hv]

theorem interior_ordinates (S : Setting a h b c d e f G O P) :
    O.2 ≤ 1-s ∧ P.2 ≤ 1-s := by
  have hO := S.in_octagon 8 (by decide) S.O_in
  have hP := S.in_octagon 9 (by decide) S.P_in
  have cO : OrientHolds true (sarea (W 4) (W 5) (W 8)) := hO 4
  have cP : OrientHolds true (sarea (W 4) (W 5) (W 9)) := hP 4
  have fO : OrientHolds true (sarea (W 5) (W 7) (W 8)) := S.O_in.2.2.2.2.2.1
  have fP : OrientHolds true (sarea (W 5) (W 7) (W 9)) := S.P_in.2.2.2.2.2.1
  exact ⟨ordinate_upper S
    (actual_area S (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) fO)
    (actual_area S (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) cO),
    ordinate_upper S
    (actual_area S (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) fP)
    (actual_area S (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) cP)⟩

theorem abscissa_gap (S : Setting a h b c d e f G O P)
    (hw : ∀ i, lineWord V O P i = arcWord 5 2 i) :
    2*s ≤ (h-a)*(P.1-O.1) := by
  have ho : OrientHolds false (sarea (W 0) (W 8) (W 9)) := by
    change sarea (0,a) O P < 0
    rw [← sarea_cycle (0,a) O P]
    exact (EightBoundary.lineWord_false (S.nonzero_line 0)).mp ((hw 0).trans (by decide))
  have hp : OrientHolds true (sarea (W 7) (W 8) (W 9)) := by
    change 0 < sarea (0,h) O P
    rw [← sarea_cycle (0,h) O P]
    exact EightBoundary.lineWord_true.mp ((hw 7).trans (by decide))
  have hO := actual_area S (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ho
  have hP := actual_area S (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp
  change s ≤ -sarea (0,a) O P at hO
  change s ≤ sarea (0,h) O P at hP
  unfold sarea at hO hP
  linarith only [hO,hP]

theorem scaled_gap {extra : Bool} (S : Setting a h b c d e f G O P)
    (hh : h ≤ (highH extra : ℝ)) {x : ℝ} (hx : 0 ≤ x) {m : ℝ}
    (hm : m*s ≤ (h-a)*x) : m*(lowX extra : ℝ) ≤ x := by
  have B := boundaryBounds_of_min S.anchors (threshold_lt_Astar.le.trans S.clearance)
  have ha : (eta : ℝ) ≤ a := by simpa [eta,Metric.eta] using B.leftLower.le
  have hspan := sub_le_sub hh ha
  have haux := hm.trans (mul_le_mul_of_nonneg_right hspan hx)
  have hd : (0 : ℝ) < (highH extra : ℝ)-(eta : ℝ) := by
    cases extra <;> norm_num [highH,eta,Metric.hMax,Metric.eta,Metric.σ]
  have hl : (lowX extra : ℝ) = s/((highH extra : ℝ)-(eta : ℝ)) := by
    unfold lowX σ Metric.σ
    push_cast
    ring
  rw [hl,← mul_div_assoc]
  exact (div_le_iff₀ hd).mpr (by linarith only [haux])

private theorem extend_box (S : Setting a h b c d e f G O P)
    (extra : Bool) (ht : h ≤ (highH extra : ℝ))
    (h9 : ∀ i, i < 9 → (low extra i : ℝ) ≤ z i ∧ z i ≤ (high extra i : ℝ)) : Box extra z := by
  have hm := threshold_lt_Astar.le.trans S.clearance
  have B := boundaryBounds_of_min S.anchors hm
  obtain ⟨_,hOhi,hOy⟩ := interiorBounds B hm 8 (by decide) S.O_open
  obtain ⟨_,hPhi,hPy⟩ := interiorBounds B hm 9 (by decide) S.P_open
  obtain ⟨hOy',hPy'⟩ := interior_ordinates S
  have hOf := scaled_gap S ht S.O_open.1.le (m := 1) (by simpa using (abscissa S).1)
  have hPf := scaled_gap S ht S.P_open.1.le (m := 1) (by simpa using (abscissa S).2)
  intro i
  by_cases hi : i < 9
  · exact h9 i hi
  by_cases h : i < 13
  · interval_cases i
    · exact ⟨by simpa [low,coordinates] using hOf,by simpa [high,coordinates,ell,Metric.ell,sevenConfig] using hOhi.le⟩
    · exact ⟨by simpa [low,coordinates,eta,Metric.eta,sevenConfig] using hOy.le,by simpa [high,coordinates,σ,Metric.σ] using hOy'⟩
    · exact ⟨by simpa [low,coordinates] using hPf,by simpa [high,coordinates,ell,Metric.ell,sevenConfig] using hPhi.le⟩
    · exact ⟨by simpa [low,coordinates,eta,Metric.eta,sevenConfig] using hPy.le,by simpa [high,coordinates,σ,Metric.σ] using hPy'⟩
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 13 ≤ i)
    cases extra <;> norm_num [Nat.add_comm 13,low,high,coordinates,Metric.physical,Metric.low,Metric.high]

theorem common_box (S : Setting a h b c d e f G O P) :
    Box false z := by
  have hC := Metric.box S
  apply extend_box S false (hC 7).2
  intro i hi
  interval_cases i
  · exact hC 0
  · exact hC 1
  · exact hC 2
  · exact hC 3
  · exact hC 4
  · exact hC 5
  · exact hC 6
  · exact hC 7
  · exact hC 8

theorem strong_support (S : Setting a h b c d e f G O P)
    (hO : InTriangle O (0,a) G (0,h)) :
    (149/20)*s ≤ f*(1-a) ∧
    (149/20)*s*(f-G.1) ≤ f*f*(G.2-a)-f*G.1*(1-a) ∧
    3*s ≤ G.1*(h-a) ∧ 2*s ≤ (h-a)*(G.1-O.1) := by
  obtain ⟨⟨ha,hah,hh,hb,_,hc,_,_,_,hbf,hfc⟩,_,_⟩ := S.anchors
  obtain ⟨z₀,hg,hz,hz₁,hzarea⟩ := upper_support_height S
  have h32 : 93/2000 ≤ minTriangleArea ![(0,a),G,(0,h),O] := by
    have hc := select_clearance S ![0,6,7,8] (by decide) (by decide) (by decide)
    have he : W ∘ ![0,6,7,8] = ![(0,a),G,(0,h),O] := by
      funext i
      fin_cases i <;> rfl
    rwa [he] at hc
  have hA := ThresholdCosts.triangle_one (Or.inl hO) h32
  rw [abs_of_pos (inTri_pos hO)] at hA
  have hA' : 3*s ≤ (h-a)*G.1 := by unfold sarea at hA; linarith only [hA]
  have hF := S.hull_area 5 6 7 (by decide) (by decide)
  change s ≤ sarea (f,1) G (0,h) at hF
  rw [hzarea,mul_comm (f-G.1)] at hF
  let p := h-a
  let q := G.1
  let r := z₀-h
  let t := f-G.1
  have hp : 0 ≤ p := sub_nonneg.mpr hah.le
  have hq : 0 ≤ q := S.G_open.1.le
  have hr : 0 ≤ r := sub_nonneg.mpr hz.le
  have ht : 0 ≤ t := sub_nonneg.mpr hg.le
  change 3*s ≤ p*q at hA'
  change s ≤ r*t at hF
  have hprod := mul_le_mul hA' hF (by norm_num : 0 ≤ s) (mul_nonneg hp hq)
  have hq2 : (69/20*s)^2 ≤ (p*t+r*q)^2 := by
    nlinarith only [hprod,sq_nonneg (p*t-r*q)]
  have hcost := le_of_sq_le_sq hq2 (add_nonneg (mul_nonneg hp ht) (mul_nonneg hr hq))
  have hhcost : (149/20)*s ≤ f*(z₀-a) := by
    dsimp [p,q,r,t] at hA' hF hcost
    linarith only [hA',hF,hcost]
  have hf : 0 < f := hb.trans_le hbf
  have hSup : (149/20)*s*(f-G.1) ≤ f*f*(G.2-a)-f*G.1*(1-a) := by
    have hzEq : (f-G.1)*z₀ = f*G.2-G.1 := by
      unfold sarea at hzarea
      linarith only [hzarea]
    calc
      (149/20)*s*(f-G.1) ≤ f*(z₀-a)*(f-G.1) := mul_le_mul_of_nonneg_right hhcost ht
      _ = f*((f-G.1)*z₀)-f*a*(f-G.1) := by ring
      _ = _ := by rw [hzEq]; ring
  have h₁ : OrientHolds true (sarea (W 0) (W 6) (W 8)) := hO.1
  have h₂ : OrientHolds true (sarea (W 6) (W 7) (W 8)) := hO.2.1
  have hG1 := actual_area S (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h₁
  have hG2 := actual_area S (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h₂
  change s ≤ sarea (0,a) G O at hG1
  change s ≤ sarea G (0,h) O at hG2
  exact ⟨hhcost.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hz₁.le a) hf.le),hSup,
    by linarith only [hA'],by unfold sarea at hG1 hG2; linarith only [hG1,hG2]⟩

private theorem strong_height {u : ℝ}
    (hq : 0 ≤ (1-(ell : ℝ))*(u-(eta : ℝ))*(1-u)-3*s*(1-u)-s*(u-(eta : ℝ))) :
    (257/500 : ℝ) ≤ u ∧ u ≤ 203/250 := by
  have he : (1-(ell : ℝ))*(u-(eta : ℝ))*(1-u)-3*s*(1-u)-s*(u-(eta : ℝ)) =
      -(492588700*u^2-652994170*u+205585707)/550630000 := by
    norm_num [eta,ell,Metric.eta,Metric.ell]
    ring
  rw [he] at hq
  constructor <;> by_contra! hu
  · nlinarith only [hq,hu,sq_nonneg (u-257/500)]
  · nlinarith only [hq,hu,sq_nonneg (u-203/250)]

theorem strong_box (S : Setting a h b c d e f G O P)
    (hO : InTriangle O (0,a) G (0,h)) : Box true z := by
  obtain ⟨⟨ha,hah,hh,hb,hbc,hc,hd,hde,he,hbf,hfc⟩,_,hdh⟩ := S.anchors
  obtain ⟨hK,_,h3,h2⟩ := strong_support S hO
  obtain ⟨_,hgf,_,_,_⟩ := upper_support_height S
  have B := Metric.box S
  have hf := hb.trans_le hbf
  have hf₁ := hfc.trans_lt hc
  have haL : (eta : ℝ) ≤ a := (B 0).1
  have hdL : (eta : ℝ) ≤ d := (B 3).1
  have hfU : f ≤ 1-(ell : ℝ) := by simpa [Metric.physical,Metric.high] using (B 5).2
  have hfg := S.hull_area 5 6 7 (by decide) (by decide)
  simp [capHull,sarea] at hfg
  have hFG : s ≤ (f-G.1)*(1-h) := by
    nlinarith only [hfg,mul_nonneg hf.le (sub_nonneg.mpr S.G_open.2.2.2.le)]
  have hz : h+s ≤ G.2 := by
    have hp : 0 < (G.2-h)*f := by
      nlinarith only [hfg,mul_nonneg S.G_open.1.le (sub_nonneg.mpr hh.le)]
    have hp' := pos_of_mul_pos_left hp hf.le
    nlinarith only [hfg,mul_nonneg S.G_open.1.le (sub_nonneg.mpr hh.le),
      mul_nonneg (sub_nonneg.mpr hf₁.le) hp'.le]
  have hspan : h-a ≤ h-(eta : ℝ) := sub_le_sub_left haL h
  have hspan₀ : 0 ≤ h-(eta : ℝ) := (sub_nonneg.mpr hah.le).trans hspan
  have h3' := h3.trans (mul_le_mul_of_nonneg_left hspan S.G_open.1.le)
  have hlo := mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_right h3' (sub_nonneg.mpr hh.le))
      (mul_le_mul_of_nonneg_right hFG hspan₀)) (show (1:ℝ) ≥ 0 by norm_num)
  have hhi := mul_le_mul_of_nonneg_right hfU (mul_nonneg hspan₀ (sub_nonneg.mpr hh.le))
  have hq : 0 ≤ (1-(ell : ℝ))*(h-(eta : ℝ))*(1-h)-3*s*(1-h)-s*(h-(eta : ℝ)) := by
    nlinarith only [hlo,hhi]
  have ⟨hhL,hhU⟩ := strong_height hq
  have hu : h ≤ (highH true : ℝ) := by simpa [highH] using hhU
  have h_l : (lowH true : ℝ) ≤ h := by simpa [lowH] using hhL
  have hfL : (lowF : ℝ) ≤ f := by
    have he : (lowF : ℝ) = (149/20)*s/(1-(eta : ℝ)) := by
      unfold lowF K σ Metric.σ
      push_cast
      ring
    rw [he,div_le_iff₀ (by norm_num [eta,Metric.eta])]
    exact hK.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left haL 1) hf.le)
  have haU : a ≤ 1-(↑(K*σ) : ℝ) := by
    norm_num [K,σ,Metric.σ]
    nlinarith only [hK,mul_nonneg (sub_nonneg.mpr hf₁.le) (by linarith only [hah,hh] : 0 ≤ 1-a)]
  have hcL := hfL.trans hfc
  have heL : (lowE : ℝ) ≤ e := by
    have hp : (0 : ℝ) < 1-(lowF : ℝ) := by norm_num [lowF,K,σ,Metric.σ,eta,Metric.eta]
    have hC := S.hull_area 2 3 4 (by decide) (by decide)
    simp [capHull,sarea] at hC
    have hE : s ≤ (e-d)*(1-(lowF : ℝ)) := by
      nlinarith only [hC,mul_le_mul_of_nonneg_right (sub_le_sub_left hcL 1) (sub_nonneg.mpr hde.le)]
    have hE' := (div_le_iff₀ hp).mpr hE
    unfold lowE σ Metric.σ
    push_cast
    linarith only [hdL,hE']
  have hBg := S.hull_area 0 1 7 (by decide) (by decide)
  simp [capHull,sarea] at hBg
  have hbL := scaled_gap S hu hb.le (m := 1) (by simpa [mul_comm] using hBg)
  have hgL := scaled_gap S hu S.G_open.1.le (m := 3) (by simpa [mul_comm] using h3)
  have hgU : G.1 ≤ (↑(1-ell-σ/(1-lowH true)) : ℝ) := by
    have hp : (0 : ℝ) < 1-(lowH true : ℝ) := by norm_num [lowH]
    have he := (div_le_iff₀ hp).mpr
      (hFG.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left h_l 1) (sub_nonneg.mpr hgf.le)))
    push_cast
    unfold σ Metric.σ
    push_cast
    linarith only [he,hfU]
  apply extend_box S true hu
  intro i hi
  interval_cases i
  · exact ⟨haL,by simpa [high,coordinates,Metric.physical] using haU⟩
  · exact ⟨by simpa [low,coordinates,Metric.physical] using hbL,(B 1).2⟩
  · exact ⟨hcL,(B 2).2⟩
  · exact ⟨hdL,hdh.trans hu⟩
  · exact ⟨heL,(B 4).2⟩
  · exact ⟨hfL,(B 5).2⟩
  · exact ⟨by simpa [low,coordinates,Metric.physical] using hgL,hgU⟩
  · exact ⟨h_l,hu⟩
  · refine ⟨?_,(B 8).2⟩
    have h : (lowH true : ℝ)+s ≤ G.2 := by linarith only [h_l,hz]
    simpa [low,coordinates,Metric.physical,σ,Metric.σ] using h

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive
