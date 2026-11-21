module

public import Heilbronn.Ten.SevenBoundary.SameUpperCap.Heights
public import Heilbronn.Ten.SevenBoundary.SameUpperCap.Factors

/-! The rational coordinate box and its geometric slack variables. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SameUpperCap

/-- The two ordered cap points and the anchor and support bounds established before the rows. -/
structure Setting (a h b c d e f : ℝ) (G X : Point) : Prop where
  bounds : BoundaryBounds a h b c d e f
  clearance : 93 / 2000 ≤ minTriangleArea (capNine a h b c d e f G X)
  G_cap : InTriangle G (0,h) (f,1) (0,1)
  X_fgh : InTriangle X (f,1) G (0,h)
  X_afg : InTriangle X (0,a) (f,1) G
  G_square : InOpenSquare G
  X_square : InOpenSquare X
  G_right : G.1 ≤ 1 - 7347 / 69700
  X_right : X.1 ≤ 1 - 7347 / 69700
  height_order : h < e
  cap_area : 3 * (93 / 1000 : ℝ) ≤ sarea (f,1) G (0,h)
  endpoint : (149 / 20 : ℝ) * (93 / 1000) ≤ f * (1-a)
  support : 0 ≤ f ^ 2 * (G.2-a) - f*G.1*(1-a) - (149 / 20)*(93 / 1000)*(f-G.1)

/-- The physical variables of the five rows in manuscript order. -/
def physical (a h b c d e f : ℝ) (G X : Point) : ℕ → ℝ :=
  fun i => if hi : i < 11 then (![a,b,c,d,e,f,G.1,h,G.2,X.1,X.2] : Fin 11 → ℝ) ⟨i, hi⟩ else 0

private theorem ear_pair {p q r s : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (hqs : 0 < q+s)
    (hq : 0 ≤ q) (hs : 0 ≤ s) (e₁ : (93 / 1000 : ℝ) ≤ p*q) (e₂ : (93 / 1000 : ℝ) ≤ r*s) :
    4*(93 / 1000 : ℝ) ≤ (p+r)*(q+s) := by
  have hlow : (93 / 1000 : ℝ)*(q+s) ≤ (p+r)*q*s := by
    linarith only [mul_le_mul_of_nonneg_right e₁ hs, mul_le_mul_of_nonneg_right e₂ hq]
  have hquad := mul_nonneg (add_nonneg hp hr) (sq_nonneg (q-s))
  apply le_of_mul_le_mul_right _ hqs
  linarith only [hlow, hquad]

section
variable {a h b c d e f : ℝ} {G X : Point}
local notation "V" => capNine a h b c d e f G X
local notation "s" => (93 / 1000 : ℝ)

/-- The positive signed version of the actual nine-point clearance. -/
theorem Setting.area_pos (B : Setting a h b c d e f G X) (i j k : Fin 9)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hs : 0 < sarea (V i) (V j) (V k)) :
    s ≤ sarea (V i) (V j) (V k) := by
  have h := two_le_abs (area_of_le_min B.clearance i j k hij hjk hik)
  rw [abs_of_pos hs] at h
  linarith only [h]

/-- The reflected version for negative signed triangles. -/
theorem Setting.area_neg (B : Setting a h b c d e f G X) (i j k : Fin 9)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hs : sarea (V i) (V j) (V k) < 0) :
    s ≤ -sarea (V i) (V j) (V k) := by
  have h := two_le_abs (area_of_le_min B.clearance i j k hij hjk hik)
  rw [abs_of_neg hs] at h
  linarith only [h]

theorem Setting.ears (B : Setting a h b c d e f G X) :
    s ≤ a*(c-b) ∧ s ≤ b*(h-a) ∧ s ≤ G.1*(h-a) ∧ s ≤ X.1*(h-a) ∧
    s ≤ (1-c)*(e-d) := by
  obtain ⟨⟨ha, hah, _, hb, hbc, hc, hd, hde, _, _, _⟩, _, _⟩ := B.bounds.anchors
  have hp₁ (P : Point) : sarea (0,a) (b,0) P = b*(P.2-a) + a*P.1 := by simp [sarea]
  have h₁ : sarea (V 0) (V 1) (V 2) = a*(c-b) := by change sarea (0,a) (b,0) (c,0) = _; rw [hp₁]; simp; ring
  have h₂ : sarea (V 0) (V 1) (V 7) = b*(h-a) := by change sarea (0,a) (b,0) (0,h) = _; simp [sarea]
  have h₃ : sarea (V 0) (V 6) (V 7) = G.1*(h-a) := by change sarea (0,a) G (0,h) = _; simp [sarea]
  have h₄ : sarea (V 0) (V 8) (V 7) = X.1*(h-a) := by change sarea (0,a) X (0,h) = _; simp [sarea]
  have h₅ : sarea (V 2) (V 3) (V 4) = (1-c)*(e-d) := by change sarea (c,0) (1,d) (1,e) = _; simp [sarea]; ring
  have g₁ := B.area_pos 0 1 2 (by decide) (by decide) (by decide) (by rw [h₁]; positivity)
  have g₂ := B.area_pos 0 1 7 (by decide) (by decide) (by decide) (by rw [h₂]; positivity)
  have g₃ := B.area_pos 0 6 7 (by decide) (by decide) (by decide) (by rw [h₃]; exact mul_pos B.G_square.1 (sub_pos.mpr hah))
  have g₄ := B.area_pos 0 8 7 (by decide) (by decide) (by decide) (by rw [h₄]; exact mul_pos B.X_square.1 (sub_pos.mpr hah))
  have g₅ := B.area_pos 2 3 4 (by decide) (by decide) (by decide) (by rw [h₅]; positivity)
  rw [h₁] at g₁
  rw [h₂] at g₂
  rw [h₃] at g₃
  rw [h₄] at g₄
  rw [h₅] at g₅
  exact ⟨g₁, g₂, g₃, g₄, g₅⟩

/-- The two stronger ear products. -/
theorem Setting.ear_products (B : Setting a h b c d e f G X) :
    4*s ≤ h*c ∧ 4*s ≤ e*(1-b) := by
  obtain ⟨⟨ha, hah, _, hb, hbc, hc, hd, hde, _, _, _⟩, _, _⟩ := B.bounds.anchors
  obtain ⟨habc, habh, -, -, hcde⟩ := B.ears
  have e₁ := ear_pair ha.le (sub_nonneg.mpr hah.le) (by linarith only [hb, hbc] : 0 < (c-b)+b)
    (sub_nonneg.mpr hbc.le) hb.le habc (by linarith only [habh])
  have hdet : sarea (V 1) (V 2) (V 3) = d*(c-b) := by change sarea (b,0) (c,0) (1,d) = _; simp [sarea]; ring
  have hbcd := B.area_pos 1 2 3 (by decide) (by decide) (by decide) (by rw [hdet]; positivity)
  rw [hdet] at hbcd
  have e₂ := ear_pair hd.le (sub_nonneg.mpr hde.le) (by linarith only [hbc, hc] : 0 < (c-b)+(1-c))
    (sub_nonneg.mpr hbc.le) (sub_nonneg.mpr hc.le) hbcd (by linarith only [hcde])
  exact ⟨by linarith only [e₁], by linarith only [e₂]⟩

/-- Upper cap coordinates sharpen the two height bounds and the abscissa of `G`. -/
theorem Setting.cap_coordinates (B : Setting a h b c d e f G X) :
    h ≤ (hMax : ℝ) ∧ h + 3*s ≤ G.2 ∧ h+s ≤ X.2 ∧ G.1 < f ∧
    3*s ≤ (f-G.1)*(1-h) := by
  obtain ⟨⟨ha, hah, hh, hb, _, hc, _, _, _, hbf, hfc⟩, _, _⟩ := B.bounds.anchors
  have hf := hb.trans_le hbf
  have hf₁ := hfc.trans_lt hc
  have hcap : 3*s ≤ f*(G.2-h) - G.1*(1-h) := by
    have he : sarea (f,1) G (0,h) = f*(G.2-h) - G.1*(1-h) := by simp [sarea]; ring
    rw [← he]; exact B.cap_area
  have hnon := mul_nonneg B.G_square.1.le (sub_nonneg.mpr hh.le)
  have hz : 0 < G.2-h := pos_of_mul_pos_right (by linarith only [hcap, hnon]) hf.le
  have hgz := mul_le_mul_of_nonneg_right hf₁.le hz.le
  have h₁ : h + 3*s ≤ G.2 := by linarith only [hcap, hnon, hgz]
  have h₂ : h ≤ (hMax : ℝ) := by norm_num [hMax, σ]; linarith only [h₁, B.G_square.2.2.2]
  have hxdet : sarea (V 7) (V 5) (V 8) = f*(X.2-h)-(1-h)*X.1 := by
    change sarea (0,h) (f,1) X = _; simp [sarea]
  have hx := B.area_pos 7 5 8 (by decide) (by decide) (by decide) B.X_fgh.2.2
  rw [hxdet] at hx
  have hnon' := mul_nonneg (sub_nonneg.mpr hh.le) B.X_square.1.le
  have hxy : 0 < X.2-h := pos_of_mul_pos_right (by linarith only [hx, hnon']) hf.le
  have h₃ : h+s ≤ X.2 := by linarith only [hx, hnon', mul_le_mul_of_nonneg_right hf₁.le hxy.le]
  have h₄ : 3*s ≤ (f-G.1)*(1-h) := by
    linarith only [hcap, mul_nonneg hf.le (sub_nonneg.mpr B.G_square.2.2.2.le)]
  have hg := pos_of_mul_pos_left (by linarith only [h₄] : 0 < (f-G.1)*(1-h)) (sub_nonneg.mpr hh.le)
  exact ⟨h₂, h₁, h₃, sub_pos.mp hg, h₄⟩

/-- The box in the manuscript, with zero padding after the eleven physical coordinates. -/
theorem Setting.box (B : Setting a h b c d e f G X) :
    ∀ i, (low i : ℝ) ≤ physical a h b c d e f G X i ∧
      physical a h b c d e f G X i ≤ (high i : ℝ) := by
  obtain ⟨⟨ha, hah, hh, hb, hbc, hc, hd, hde, he, hbf, hfc⟩, _, _⟩ := B.bounds.anchors
  have hf := hb.trans_le hbf
  have hf₁ := hfc.trans_lt hc
  have hh₀ := ha.trans hah
  have hb₁ := hbc.trans hc
  obtain ⟨hH, hGheight, hXheight, hGx, hGcost⟩ := B.cap_coordinates
  obtain ⟨-, hBL, hGL, hXL, hCDE⟩ := B.ears
  have hEar := B.ear_products.1
  have aLo : (eta : ℝ) ≤ a := by norm_num [eta]; exact B.bounds.leftLower.le
  have dLo : (eta : ℝ) ≤ d := by norm_num [eta]; exact B.bounds.rightLower.le
  have cHi : c ≤ 1 - (ell : ℝ) := by norm_num [ell]; linarith only [B.bounds.lowerRight]
  have bHi : b ≤ 1 - (ell : ℝ) := hbc.le.trans cHi
  have fHi : f ≤ 1 - (ell : ℝ) := hfc.trans cHi
  have aHi : a ≤ 1 - ((K*σ : ℚ) : ℝ) := by
    have hh' := mul_le_mul_of_nonneg_right hf₁.le (show 0 ≤ 1-a by linarith only [hh, hah])
    norm_num [K, σ]
    linarith only [B.endpoint, hh']
  have fLo : (fMin : ℝ) ≤ f := by
    have hm : (149 / 20 : ℝ)*(93/1000) ≤ f * (1 - (eta : ℝ)) :=
      B.endpoint.trans (mul_le_mul_of_nonneg_left (by linarith only [aLo]) hf.le)
    have hh' : (0 : ℝ) < 1 - (eta : ℝ) := by norm_num [eta]
    have e := (div_le_iff₀ hh').2 hm
    simpa [fMin, K, σ] using e
  have cLo : (fMin : ℝ) ≤ c := fLo.trans hfc
  have eLo : (eMin : ℝ) ≤ e := by
    have hh' : (0 : ℝ) < 1 - (fMin : ℝ) := by norm_num [fMin, K, σ, eta]
    have hm : s ≤ (1-(fMin : ℝ))*(e-d) := hCDE.trans
      (mul_le_mul_of_nonneg_right (by linarith only [cLo]) (sub_nonneg.mpr hde.le))
    have hdv : s / (1-(fMin : ℝ)) ≤ e-d := (div_le_iff₀ hh').2 (by linarith only [hm])
    have he' : (eta : ℝ) + s / (1-(fMin : ℝ)) ≤ e := by linarith only [hdv, dLo]
    simpa [eMin, σ] using he'
  have hLo : (hMin : ℝ) ≤ h := by
    have hh' : (0 : ℝ) < 1 - (ell : ℝ) := by norm_num [ell]
    have hh'' := mul_le_mul_of_nonneg_left cHi hh₀.le
    have hdiv := (div_le_iff₀ hh').2 (show 4*s ≤ h*(1-(ell : ℝ)) by linarith only [hh'', hEar])
    simpa [hMin, σ] using hdiv
  have xLo_aux {x : ℝ} (hx : 0 ≤ x) (hmin : s ≤ x*(h-a)) : (xMin : ℝ) ≤ x := by
    have hh' : (0 : ℝ) < (hMax : ℝ) - (eta : ℝ) := by norm_num [hMax, eta, σ]
    have hprod := mul_le_mul_of_nonneg_left (show h-a ≤ (hMax : ℝ) - (eta : ℝ) by linarith only [hH, aLo]) hx
    have hdiv := (div_le_iff₀ hh').2 (hmin.trans hprod)
    simpa [xMin, σ] using hdiv
  have bLo := xLo_aux hb.le hBL
  have gLo := xLo_aux B.G_square.1.le hGL
  have xLo := xLo_aux B.X_square.1.le hXL
  have gHi : G.1 ≤ (gMax : ℝ) := by
    have h₀ : 0 ≤ f-G.1 := sub_nonneg.mpr hGx.le
    have hden : (0 : ℝ) < 1-(hMin : ℝ) := by norm_num [hMin, ell, σ]
    have hprod := mul_le_mul_of_nonneg_left (show 1-h ≤ 1-(hMin : ℝ) by linarith only [hLo]) h₀
    have hdiv := (div_le_iff₀ hden).2 (show 3*s ≤ (f-G.1)*(1-(hMin : ℝ)) from hGcost.trans hprod)
    have hh' : G.1 ≤ 1-(ell : ℝ)-3*s/(1-(hMin : ℝ)) := by linarith only [hdiv, fHi]
    simpa [gMax, σ] using hh'
  intro i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  · exact ⟨aLo, by change a ≤ ((1 - K*σ : ℚ) : ℝ); push_cast; exact_mod_cast aHi⟩
  · exact ⟨bLo, by change b ≤ ((1 - ell : ℚ) : ℝ); push_cast; exact bHi⟩
  · exact ⟨cLo, by change c ≤ ((1 - ell : ℚ) : ℝ); push_cast; exact cHi⟩
  · exact ⟨dLo, by change d ≤ ((1 : ℚ) : ℝ); norm_num; linarith only [hde,he]⟩
  · exact ⟨eLo, by change e ≤ ((1 : ℚ) : ℝ); norm_num; exact he.le⟩
  · exact ⟨fLo, by change f ≤ ((1 - ell : ℚ) : ℝ); push_cast; exact fHi⟩
  · exact ⟨gLo, gHi⟩
  · exact ⟨hLo, hH⟩
  · constructor
    · change ((hMin + 3*σ : ℚ) : ℝ) ≤ G.2
      push_cast
      norm_num [σ]
      linarith only [hLo, hGheight]
    · change G.2 ≤ ((1 : ℚ) : ℝ)
      norm_cast
      exact B.G_square.2.2.2.le
  · refine ⟨xLo, ?_⟩
    change ((X.1 : ℝ) ≤ ((1-ell : ℚ) : ℝ))
    norm_num [ell]
    linarith only [B.X_right]
  · constructor
    · change ((hMin + σ : ℚ) : ℝ) ≤ X.2
      push_cast
      norm_num [σ]
      linarith only [hLo, hXheight]
    · change X.2 ≤ ((1 : ℚ) : ℝ)
      norm_cast
      exact B.X_square.2.2.2.le
  · have hi : ¬ i+1+1+1+1+1+1+1+1+1+1+1 < 11 := by omega
    simp [physical, hi, low, high]

end
end Heilbronn.Ten.SevenBoundary.SameUpperCap
