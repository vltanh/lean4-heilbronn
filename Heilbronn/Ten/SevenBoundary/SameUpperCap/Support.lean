module

public import Heilbronn.Nine.TypeII.TypeII.EndpointTriangle

/-! The left upper cap support triangle and its interior point in
`N7_SAME_UPPER_CAP.md`, §§1–2. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SameUpperCap

open Heilbronn.Nine.TypeII

private def s : ℝ := 93 / 1000

private theorem s_pos : 0 < s := by norm_num [s]

/-- The normalized support at the two prescribed endpoints excludes its outer sector. -/
private theorem not_beyond_support {U V W H G X : Point}
    (hS : IsSupportTriangle U V W H G X) (hΔ₁ : sarea U V W ≤ 1)
    (hm : 93 / 2000 ≤ minTriangleArea ![U, V, H, G, X]) : sarea H G X < 0 := by
  obtain ⟨a, b, c, d, e, g, h, f, hdet, hU, hV, -, hH, hG, hN⟩ := exists_affineMap_hsNormal hS
  let T := affineMap a b c d e g
  have hΔ : 0 < sarea U V W := hS.1
  have he : T ∘ ![U, V, H, G, X] = hsConfig h f (T X) := by
    funext i
    fin_cases i
    exacts [hU, hV, hH, hG, rfl]
  let τ := s / sarea U V W
  have hτ : 0 < τ := div_pos s_pos hΔ
  have ht : τ / 2 ≤ minTriangleArea (hsConfig h f (T X)) := by
    rw [← he]
    change τ / 2 ≤ minTriangleArea (affineMap a b c d e g ∘ ![U, V, H, G, X])
    rw [minTriangleArea_affineMap, hdet, abs_of_pos (one_div_pos.mpr hΔ)]
    have e : τ / 2 = (1 / sarea U V W) * (93 / 2000) := by unfold τ s; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hm (one_div_pos.mpr hΔ).le
  have hpos := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 93 / 2000) hm
  have hne := sarea_ne_zero_of_min_pos hpos 2 3 4 (by decide) (by decide) (by decide)
  change sarea H G X ≠ 0 at hne
  by_contra! hn
  have hp : 0 < sarea (hsH h) (hsF f) (T X) := by
    rw [← hH, ← hG, sarea_affineMap, hdet]
    exact mul_pos (one_div_pos.mpr hΔ) (lt_of_le_of_ne hn hne.symm)
  obtain hI | hII | hIII | hIV | hV := (hsNormal_five_cells hN hτ ht).1
  · exact (not_lt_of_ge hp.le) hI.2.2
  · exact (not_lt_of_ge hp.le) hII.2.2
  · exact (not_lt_of_ge hp.le) hIII.2.2
  · exact (not_lt_of_ge hp.le) hIV.2.2
  have htmax := (inCellV_bound hN hτ ht hV).2.1
  have hcap : s ≤ τ := (le_div_iff₀ hΔ).2 (by linarith only [mul_le_mul_of_nonneg_left hΔ₁ s_pos.le])
  have hr : Real.sqrt 5 < (161 / 72 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  unfold s at hcap
  linarith only [htmax, hcap, hr]

private theorem fan_cost {A B C X : Point} (_h : InTriangle X A B C)
    (h₁ : s ≤ sarea A B X) (h₂ : s ≤ sarea B C X) (h₃ : s ≤ sarea C A X) :
    3 * s ≤ sarea A B C := by
  linarith only [h₁, h₂, h₃, sarea_add_sarea_add_sarea A B C X]

private theorem product_cost {L u v t r : ℝ} (hL : 0 < L)
    (hu : 0 ≤ u) (hu₁ : u ≤ 1) (hv : 0 ≤ v) (hv₁ : v ≤ 1)
    (ht : 0 ≤ t) (hr : 0 ≤ r) (h₁ : t ≤ L * (u*v)) (h₂ : r ≤ L * ((1-u)*(1-v))) :
    t + r + 2 * Real.sqrt (t*r) ≤ L := by
  have ht' : t / L ≤ u*v := (div_le_iff₀ hL).2 (by linarith only [h₁])
  have hr' : r / L ≤ (1-u)*(1-v) := (div_le_iff₀ hL).2 (by linarith only [h₂])
  have hp := hs_product_bound hu hu₁ hv hv₁ (div_nonneg hr hL.le) ht' hr'
  have he : Real.sqrt (t / L * (r / L)) = Real.sqrt (t*r) / L := by
    rw [div_mul_div_comm, ← pow_two, Real.sqrt_div (mul_nonneg ht hr), Real.sqrt_sq_eq_abs, abs_of_pos hL]
  rw [he, ← add_div, ← mul_div_assoc, ← add_div, div_le_iff₀ hL, one_mul] at hp
  exact hp

/-- A pair of actual points in the left cap can be ordered so that the second lies in both
actual triangles `FGH` and `AFG`. The support cost is the paper's cubic `SUP`. -/
theorem left_cap_support {a h f : ℝ} {G X : Point}
    (ha : 0 < a) (hah : a < h) (hh : h < 1) (hf : 0 < f) (hf₁ : f < 1)
    (hG : InTriangle G (0,h) (f,1) (0,1)) (hX : InTriangle X (0,h) (f,1) (0,1))
    (hGX : 0 < sarea (f,1) G X)
    (hm : 93 / 2000 ≤ minTriangleArea ![(0,a), (f,1), (0,h), G, X]) :
    InTriangle X (f,1) G (0,h) ∧ InTriangle X (0,a) (f,1) G ∧
      3 * (93 / 1000 : ℝ) ≤ sarea (f,1) G (0,h) ∧
      (149 / 20 : ℝ) * (93 / 1000) ≤ f * (1-a) ∧
      0 ≤ f ^ 2 * (G.2 - a) - f * G.1 * (1-a) - (149 / 20) * (93 / 1000) * (f-G.1) := by
  let A : Point := (0,a)
  let F : Point := (f,1)
  let H : Point := (0,h)
  let g := G.1
  let z := G.2
  let x := X.1
  let y := X.2
  have hg : 0 < g := by
    have eg : sarea (0,1) (0,h) G = (1-h)*g := by unfold sarea g; simp; ring
    have hp := hG.2.2
    rw [eg] at hp
    exact pos_of_mul_pos_right hp (by linarith)
  have hz₁ : z < 1 := by
    have e := hG.2.1
    change 0 < (0-f)*(z-1) - (1-1)*(g-f) at e
    have hh : 0 < f*(1-z) := by linarith only [e]
    linarith only [pos_of_mul_pos_right hh hf.le]
  have hx : 0 < x := by
    have ex : sarea (0,1) (0,h) X = (1-h)*x := by unfold sarea x; simp; ring
    have hp := hX.2.2
    rw [ex] at hp
    exact pos_of_mul_pos_right hp (by linarith)
  have hy₁ : y < 1 := by
    have e := hX.2.1
    change 0 < (0-f)*(y-1) - (1-1)*(x-f) at e
    have hh : 0 < f*(1-y) := by linarith only [e]
    linarith only [pos_of_mul_pos_right hh hf.le]
  have hHG : 0 < f*(z-h) - (1-h)*g := by simpa [sarea, g, z] using hG.1
  have hHX : 0 < f*(y-h) - (1-h)*x := by simpa [sarea, x, y] using hX.1
  have hg' : 0 < f-g := by
    apply pos_of_mul_pos_right _ (sub_nonneg.mpr hh.le)
    nlinarith only [hHG, mul_pos hf (sub_pos.mpr hz₁)]
  have hx' : 0 < f-x := by
    apply pos_of_mul_pos_right _ (sub_nonneg.mpr hh.le)
    nlinarith only [hHX, mul_pos hf (sub_pos.mpr hy₁)]
  let z₀ := (f*z-g)/(f-g)
  let W : Point := (0,z₀)
  have hz₀ : h < z₀ := (lt_div_iff₀ hg').2 (by linarith only [hHG])
  have hz₀₁ : z₀ < 1 := (div_lt_iff₀ hg').2 (by linarith only [mul_pos hf (sub_pos.mpr hz₁)])
  have hza : 0 < z₀-a := by linarith only [hah, hz₀]
  let L := f*(z₀-a)
  have hL : 0 < L := mul_pos hf hza
  have hΔ : sarea A F W = L := by simp [A, F, W, L, sarea]
  have hL₀ : L ≤ f*(1-a) := mul_le_mul_of_nonneg_left (by linarith only [hz₀₁]) hf.le
  have hL₁ : L ≤ 1 := by
    have hprod := mul_le_mul hf₁.le (show 1-a ≤ 1 by linarith only [ha]) (by linarith only [ha, hah, hh]) (by norm_num : (0 : ℝ) ≤ 1)
    linarith only [hL₀, hprod]
  have hWFG : sarea F W X = (f/(f-g)) * sarea F G X := by
    dsimp [F, W, z₀, g, z, sarea]
    field_simp [show f - G.1 ≠ 0 from hg'.ne']
    ring
  have hFWA : 0 < sarea F W X := hWFG ▸ mul_pos (div_pos hf hg') hGX
  have hwAx : 0 < sarea W A X := by
    have e : sarea W A X = (z₀-a)*x := by dsimp [W, A, x, sarea]; ring
    rw [e]; exact mul_pos hza hx
  have hAFx : 0 < sarea A F X := by
    have e : sarea A F X = f*(y-a) - (1-a)*x := by simp [sarea, A, F, x, y]
    rw [e]
    nlinarith only [hHX, mul_pos (sub_pos.mpr hah) hx']
  have hXW : X ∈ convexHull ℝ ({A,F,W} : Set Point) :=
    mem_convexHull_of_sarea (hΔ ▸ hL) hFWA.le hwAx.le hAFx.le
  let u := (h-a)/(z₀-a)
  let v := g/f
  have hu : 0 < u := div_pos (sub_pos.mpr hah) hza
  have hu₁ : u < 1 := (div_lt_one hza).2 (by linarith only [hz₀])
  have hv : 0 < v := div_pos hg hf
  have hv₁ : v < 1 := (div_lt_one hf).2 (by linarith only [hg'])
  have gfactor : z = v + (1-v)*z₀ := by
    dsimp [v, z₀]
    field_simp [hf.ne', hg'.ne']
    ring
  have hSeg : H ∈ openSegment ℝ A W := by
    refine ⟨1-u, u, sub_pos.mpr hu₁, hu, by ring, ?_⟩
    ext
    · simp [A, H, W]
    · dsimp [A, H, W, u]
      field_simp [hza.ne']
      ring
  have gSeg : G ∈ openSegment ℝ F W := by
    refine ⟨v, 1-v, hv, sub_pos.mpr hv₁, by ring, ?_⟩
    ext
    · change v*f+(1-v)*0 = g
      simp only [mul_zero, add_zero, v, div_mul_cancel₀ _ hf.ne']
    · change v*1+(1-v)*z₀ = z
      linarith only [gfactor]
  have hS : IsSupportTriangle A F W H G X := ⟨hΔ ▸ hL, hSeg, gSeg, hXW⟩
  have hHGx := not_beyond_support hS (hΔ ▸ hL₁) hm
  have hFGHx : InTriangle X F G H := ⟨hGX, by rwa [sarea_swap₁₂, neg_pos], by exact hX.1⟩
  let P : Fin 5 → Point := ![A,F,H,G,X]
  have clear (i j k : Fin 5) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
      s ≤ |sarea (P i) (P j) (P k)| := by
    have hbound := two_le_abs (area_of_le_min hm i j k hij hjk hik)
    unfold s
    linarith only [hbound]
  have hgAH : 0 < sarea A G H := by
    simpa [sarea, A, H, g] using mul_pos hg (sub_pos.mpr hah)
  have hgFGH (j : Fin 5) (hi : j ≠ 4) (k : Fin 5) (hk : k ≠ 4) (hjk : j ≠ k)
      (hs : 0 < sarea (P j) (P k) X) : s ≤ sarea (P j) (P k) X := by
    have h := clear j k 4 hjk hk hi
    change s ≤ |sarea (P j) (P k) X| at h
    rwa [abs_of_pos hs] at h
  have hcostFGH : 3*s ≤ sarea F G H := fan_cost hFGHx
    (hgFGH 1 (by decide) 3 (by decide) (by decide) hFGHx.1)
    (hgFGH 3 (by decide) 2 (by decide) (by decide) hFGHx.2.1)
    (hgFGH 2 (by decide) 1 (by decide) (by decide) hFGHx.2.2)
  have hAGH : sarea A G H = L*(u*v) := by
    dsimp [A,H,L,u,v,g,sarea]
    field_simp [hza.ne', hf.ne']
    ring
  have hFGH : sarea F G H = L*((1-u)*(1-v)) := by
    have eq : sarea F G H = (f-g)*(z₀-h) := by
      dsimp [F,H,z₀,g,z,sarea]
      field_simp [show f - G.1 ≠ 0 from hg'.ne']
      ring
    rw [eq]
    dsimp [L,u,v]
    field_simp [hza.ne', hf.ne']
    ring
  have cost {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (h₁ : t ≤ sarea A G H) (h₂ : r ≤ sarea F G H) :=
    product_cost hL hu.le hu₁.le hv.le hv₁.le ht hr (hAGH ▸ h₁) (hFGH ▸ h₂)
  have hbase : s ≤ sarea A G H := by
    have h := clear 0 3 2 (by decide) (by decide) (by decide)
    change s ≤ |sarea A G H| at h
    rwa [abs_of_pos hgAH] at h
  have h3s : 0 ≤ 3*s := mul_nonneg (by norm_num) s_pos.le
  have hc := cost s_pos.le h3s hbase hcostFGH
  have hroot : Real.sqrt (s*(3*s)) = Real.sqrt 3*s := by
    rw [mul_comm s, mul_assoc, Real.sqrt_mul (by norm_num), Real.sqrt_mul_self s_pos.le]
  rw [hroot] at hc
  have hsq : (69/40 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hK : (149 / 20 : ℝ)*s ≤ L := by
    linarith only [hc, mul_lt_mul_of_pos_right hsq s_pos]
  have hAGx : sarea A G X < 0 := by
    by_contra! hn
    have hnx := clear 0 3 4 (by decide) (by decide) (by decide)
    change s ≤ |sarea A G X| at hnx
    have hp := lt_of_lt_of_le s_pos (by simpa only [abs_of_nonneg hn] using hnx)
    have hGA : 0 < sarea H A X := by
      change 0 < (0-0)*(y-h) - (a-h)*(x-0)
      nlinarith only [mul_pos (sub_pos.mpr hah) hx]
    have hInside : InTriangle X A G H := ⟨hp, hFGHx.2.1, hGA⟩
    have hcostAGH : 3*s ≤ sarea A G H := fan_cost hInside
      (hgFGH 0 (by decide) 3 (by decide) (by decide) hp)
      (hgFGH 3 (by decide) 2 (by decide) (by decide) hFGHx.2.1)
      (hgFGH 2 (by decide) 0 (by decide) (by decide) hGA)
    have hb := cost h3s h3s hcostAGH hcostFGH
    rw [Real.sqrt_mul_self h3s] at hb
    linarith only [hb, hL₁, show (1 : ℝ) < 12*s by norm_num [s]]
  have hAFGx : InTriangle X A F G := ⟨hAFx, hGX, by rwa [sarea_swap₁₂, neg_pos]⟩
  refine ⟨hFGHx, hAFGx, hcostFGH, hK.trans hL₀, ?_⟩
  have hSUP := mul_le_mul_of_nonneg_right hK hg'.le
  have hid : L*(f-g) = f^2*(z-a) - f*g*(1-a) := by
    dsimp [L,z₀]
    field_simp [hg'.ne']
    ring
  rw [hid] at hSUP
  unfold s at hSUP
  linarith only [hSUP]

end Heilbronn.Ten.SevenBoundary.SameUpperCap
