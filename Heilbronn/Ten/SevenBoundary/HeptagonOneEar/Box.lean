module

public import Heilbronn.Ten.SevenBoundary.HeptagonOneEar.Geometry

/-! The coordinate intervals and the two paired-ear area bounds. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.HeptagonOneEar

open Nine.SevenBoundary (InHeptagon)
open Cover SignTrace Cert.Expr

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "V" => vertices a h b c d e f G O P
local notation "z" => physical a h b c d e f G O P
local notation "s" => (93 / 1000 : ℝ)

private theorem ear_product {p r q t A B F : ℝ} (hq : 0 < q) (ht : 0 < t)
    (h₁ : A*s ≤ p*q) (h₂ : B*s ≤ r*t)
    (hP : F*(q*t) ≤ (q+t)*(A*t+B*q)) : F*s ≤ (p+r)*(q+t) := by
  have hsum : s*(A*t+B*q) ≤ (p+r)*(q*t) := by
    linarith only [mul_le_mul_of_nonneg_right h₁ ht.le, mul_le_mul_of_nonneg_right h₂ hq.le]
  apply le_of_mul_le_mul_right _ (mul_pos hq ht)
  linarith only [mul_le_mul_of_nonneg_right hsum (add_nonneg hq.le ht.le),
    mul_le_mul_of_nonneg_left hP (by norm_num : 0 ≤ s)]

theorem Setting.ear_area (S : Setting a h b c d e f G O P) : 3*s ≤ (1-c)*(e-d) := by
  have h1 := S.signed_area (t := (2,3,9)) (sg := true) (by decide) (by decide) (by decide)
    (by simpa [OrientHolds,Bracket.eval,vertices,indexOrder,sevenConfig] using S.ear.1)
  have h2 := S.signed_area (t := (3,4,9)) (sg := true) (by decide) (by decide) (by decide)
    (by simpa [OrientHolds,Bracket.eval,vertices,indexOrder,sevenConfig] using S.ear.2.1)
  have h3 := S.signed_area (t := (4,2,9)) (sg := true) (by decide) (by decide) (by decide)
    (by simpa [OrientHolds,Bracket.eval,vertices,indexOrder,sevenConfig] using S.ear.2.2)
  simp only [sgArea, ite_true, Bracket.eval] at h1 h2 h3
  have he := sarea_add_sarea_add_sarea (V 2) (V 3) (V 4) (V 9)
  have hd : sarea (V 2) (V 3) (V 4) = (1-c)*(e-d) := by
    simp [vertices,indexOrder,sevenConfig,sarea]
    ring
  linarith only [h1,h2,h3,he,hd]

theorem Setting.ear_products (S : Setting a h b c d e f G O P) :
    4*s ≤ h*c ∧ ((149 / 20 : ℝ)*s) ≤ e*(1-b) := by
  obtain ⟨⟨_,_,_,hb,hbc,hc,_,_,_,_,_⟩,_,_⟩ := S.anchors
  obtain ⟨hABC,hABH,hBCD,-,-⟩ := S.ears
  refine ⟨?_,?_⟩
  · have hp := ear_product (p := a) (r := h-a) (q := c-b) (t := b) (A := 1) (B := 1) (F := 4)
      (sub_pos.mpr hbc) hb (by simpa using hABC) (by simpa [mul_comm] using hABH)
      (by nlinarith only [sq_nonneg (c-2*b)])
    linarith only [hp]
  · have hp := ear_product (p := d) (r := e-d) (q := c-b) (t := 1-c) (A := 1) (B := 3) (F := 149/20)
      (sub_pos.mpr hbc) (sub_pos.mpr hc) (by simpa using hBCD)
      (by simpa [mul_comm] using S.ear_area)
      (by nlinarith only [sq_nonneg ((1-c)-(69/40)*(c-b)), sq_nonneg (c-b)])
    linarith only [hp]

theorem Setting.height_bounds (S : Setting a h b c d e f G O P) :
    (minHeight : ℝ) ≤ h ∧ (minHeight : ℝ) ≤ e ∧ e ≤ 1-s ∧
    a ≤ 1-s ∧ d ≤ 1-2*s ∧ b ≤ 1 - 4*s/(1-s) := by
  obtain ⟨⟨ha,hah,hh,hb,hbc,hc,hd,hde,he,hbf,hfc⟩,_,_⟩ := S.anchors
  have B := boundaryBounds_of_min S.anchors S.minimum
  have hH := S.ear_products.1
  have hE : 4*s ≤ e*(1-b) :=
    (by norm_num : 4*s ≤ (149/20)*s).trans S.ear_products.2
  obtain ⟨_,hABH,_,hCDE,hEFH⟩ := S.ears
  have hgapL : s ≤ h-a := hABH.trans (by
    simpa using mul_le_mul_of_nonneg_right (hbc.trans hc).le (sub_nonneg.mpr hah.le))
  have hgapR : s ≤ e-d := hCDE.trans (by
    simpa using mul_le_mul_of_nonneg_right (show 1-c ≤ 1 by linarith only [hb,hbc]) (sub_nonneg.mpr hde.le))
  have hEU : e ≤ 1-s := by
    nlinarith only [hEFH, mul_nonneg (sub_nonneg.mpr (hfc.trans hc.le)) (sub_nonneg.mpr S.height)]
  have hm : 0 < (maxX : ℝ) := by norm_num [maxX,ell]
  have hmin : (minHeight : ℝ) = 4*s/(maxX : ℝ) := by norm_num [minHeight,σ,maxX,ell]
  have hC : c ≤ (maxX : ℝ) := by norm_num [maxX,ell]; linarith only [B.lowerRight]
  have hB : 1-b ≤ (maxX : ℝ) := by norm_num [maxX,ell]; linarith only [B.lowerLeft]
  have hhh : (minHeight : ℝ) ≤ h := by
    rw [hmin]
    exact (div_le_iff₀ hm).2 (hH.trans (mul_le_mul_of_nonneg_left hC (ha.trans hah).le))
  have hee : (minHeight : ℝ) ≤ e := by
    rw [hmin]
    exact (div_le_iff₀ hm).2 (hE.trans (mul_le_mul_of_nonneg_left hB (hd.trans hde).le))
  have hbcost := hE.trans (mul_le_mul_of_nonneg_right hEU (sub_nonneg.mpr (hbc.trans hc).le))
  have hbdiv := (div_le_iff₀ (by norm_num : 0 < 1-s)).2 (by linarith only [hbcost] : 4*s ≤ (1-b)*(1-s))
  exact ⟨hhh,hee,hEU,by linarith only [hgapL,hh],by linarith only [hgapR,hEU],by linarith only [hbdiv]⟩

private theorem upper_y {T : Point} (hA : SevenAnchors a h b c d e f) (hT : InOpenSquare T)
    (hFHT : s ≤ sarea (f,1) (0,h) T) (hEFT : s ≤ sarea (1,e) (f,1) T) : T.2 ≤ 1-s := by
  obtain ⟨⟨_,_,hh,hb,_,hc,_,_,he,hbf,hfc⟩,_,_⟩ := hA
  have hf : 0 ≤ f := hb.le.trans hbf
  have hF : 0 ≤ 1-f := sub_nonneg.mpr (hfc.trans hc.le)
  have he' := sub_nonneg.mpr he.le
  have hh' := sub_nonneg.mpr hh.le
  have hbudget : s*(2-e-h) ≤ (1-h+f*(h-e))*(1-T.2) := by
    unfold sarea at hFHT hEFT
    linarith only [mul_le_mul_of_nonneg_left hFHT he',mul_le_mul_of_nonneg_left hEFT hh']
  have hsum : 1-h+f*(h-e) ≤ 2-e-h := by
    nlinarith only [mul_nonneg hf hh',mul_nonneg hF he']
  have hlow := hbudget.trans (mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hT.2.2.2.le))
  have hend := le_of_mul_le_mul_right (by linarith only [hlow] : s*(2-e-h) ≤ (1-T.2)*(2-e-h))
    (by linarith only [he,hh] : 0 < 2-e-h)
  linarith only [hend]

theorem Setting.point_box (S : Setting a h b c d e f G O P) (i : Fin 3) :
    let T := (![G,O,P] : Fin 3 → Point) i
    (ell : ℝ) ≤ T.1 ∧ T.1 ≤ (maxX : ℝ) ∧ (eta : ℝ) ≤ T.2 ∧ T.2 ≤ 1-s := by
  dsimp only
  let T := (![G,O,P] : Fin 3 → Point) i
  have hh : InHeptagon a h b c d e f T := by fin_cases i <;> first | exact S.G_in | exact S.O_in | exact S.P_in
  have hs : InOpenSquare T := by fin_cases i <;> first | exact S.G_open | exact S.O_open | exact S.P_open
  let j := Fin.natAdd 7 i
  have hj : (sevenConfig a h b c d e f G O P) j = T := by fin_cases i <;> rfl
  have hb := interiorBounds (boundaryBounds_of_min S.anchors S.minimum) S.minimum j
    (by change 7 ≤ 7+i.val; omega) (hj.symm ▸ hs)
  dsimp only at hb
  rw [hj] at hb
  have free (k : Fin 10) (hk : k.val < 7) : k ≠ j := by
    intro he
    have e := congrArg Fin.val he
    change k.val = 7+i.val at e
    omega
  have hEFT := sarea_ge_of_le_min_of_pos (by norm_num) S.minimum 5 6 j
    (show 0 < sarea (1,e) (f,1) ((sevenConfig a h b c d e f G O P) j) from
      hj.symm ▸ hh.2.2.2.2.1) (by decide) (free 6 (by decide)) (free 5 (by decide))
  have hFHT := sarea_ge_of_le_min_of_pos (by norm_num) S.minimum 6 1 j
    (show 0 < sarea (f,1) (0,h) ((sevenConfig a h b c d e f G O P) j) from
      hj.symm ▸ hh.2.2.2.2.2.1) (by decide) (free 1 (by decide)) (free 6 (by decide))
  change 2*(93/2000) ≤ sarea (1,e) (f,1) ((sevenConfig a h b c d e f G O P) j) at hEFT
  change 2*(93/2000) ≤ sarea (f,1) (0,h) ((sevenConfig a h b c d e f G O P) j) at hFHT
  rw [hj] at hEFT hFHT
  exact ⟨by simpa [ell] using hb.1.le, by simpa [maxX,ell] using hb.2.1.le,
    by simpa [eta] using hb.2.2.le,
    upper_y S.anchors hs (by linarith only [hFHT]) (by linarith only [hEFT])⟩

theorem Setting.box (S : Setting a h b c d e f G O P) :
    ∀ i, (low i : ℝ) ≤ z i ∧ z i ≤ (high i : ℝ) := by
  have B := boundaryBounds_of_min S.anchors S.minimum
  obtain ⟨⟨_,_,hh,_,hbc,_,_,_,_,_,_⟩,_,_⟩ := S.anchors
  obtain ⟨hH,hE,hE',hA',hD',hB'⟩ := S.height_bounds
  have hc : c ≤ 1 - 7347/69700 := by linarith only [B.lowerRight]
  have h₁ := S.point_box 0
  have h₂ := S.point_box 1
  have h₃ := S.point_box 2
  change (ell : ℝ) ≤ G.1 ∧ G.1 ≤ (maxX : ℝ) ∧ (eta : ℝ) ≤ G.2 ∧ G.2 ≤ 1-s at h₁
  change (ell : ℝ) ≤ O.1 ∧ O.1 ≤ (maxX : ℝ) ∧ (eta : ℝ) ≤ O.2 ∧ O.2 ≤ 1-s at h₂
  change (ell : ℝ) ≤ P.1 ∧ P.1 ≤ (maxX : ℝ) ∧ (eta : ℝ) ≤ P.2 ∧ P.2 ≤ 1-s at h₃
  intro i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals norm_num [physical,low,high,σ,eta,ell,maxX,minHeight] at *
  exacts [
    ⟨B.leftLower.le,hA'⟩, ⟨B.lowerLeft.le,hB'⟩, ⟨B.lowerLeft.le.trans hbc.le,hc⟩,
    ⟨B.rightLower.le,hD'⟩, ⟨hE,hE'⟩, ⟨B.topLeft.le,by linarith only [B.topRight]⟩,
    ⟨h₁.1,h₁.2.1⟩, ⟨hH,hh.le⟩, ⟨h₁.2.2.1,h₁.2.2.2⟩,
    ⟨h₂.1,h₂.2.1⟩, ⟨h₂.2.2.1,h₂.2.2.2⟩,
    ⟨h₃.1,h₃.2.1⟩, ⟨h₃.2.2.1,h₃.2.2.2⟩, by rw [ite_eq_right (by omega)]; exact ⟨le_rfl,zero_le_one⟩]

end
end Heilbronn.Ten.SevenBoundary.HeptagonOneEar
