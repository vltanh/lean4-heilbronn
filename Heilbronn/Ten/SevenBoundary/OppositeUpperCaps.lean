module

public import Heilbronn.Ten.SevenBoundary.Placements
public import Heilbronn.Nine.Corners.OppositeCorners

/-!
# The two upper exterior caps cannot both be occupied

The seven-point estimate from `n10/hand/N7_OPPOSITE_UPPER_CAPS.md`.
The positive displacements from the top contact give a reciprocal
inequality. Its exact scalar bound is below the competitive threshold.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary

open Nine.TypeII (inCellV_bound_scalar)

private theorem opposite_cap_scalar {p q f h e ε η s : ℝ}
    (hs : 0 < s) (hp : 0 < p) (hp₁ : p < 1) (hq : 0 < q) (hq₁ : q < 1)
    (hf : 0 < f) (hf₁ : f < 1)
    (hleft : s ≤ f * (1 - q) * h) (hright : s ≤ (1 - f) * (1 - p) * e)
    (hcapL : s ≤ f * (q * (1 - h) - ε)) (hcapR : s ≤ (1 - f) * (p * (1 - e) - η))
    (hpair : s ≤ f*q*η + (1-f)*p*ε) : s ≤ (5 * Real.sqrt 5 - 11) / 2 := by
  have hf' : 0 < 1 - f := sub_pos.mpr hf₁
  have hp' : 0 < 1 - p := sub_pos.mpr hp₁
  have hq' : 0 < 1 - q := sub_pos.mpr hq₁
  have eL : s / (f * (1 - q)) ≤ h := (div_le_iff₀ (mul_pos hf hq')).2 (by
    linarith only [hleft])
  have eR : s / ((1 - f) * (1 - p)) ≤ e := (div_le_iff₀ (mul_pos hf' hp')).2 (by
    linarith only [hright])
  have hε : ε ≤ q * (1 - h) - s / f := by
    have hh := (div_le_iff₀ hf).2 (show s ≤ (q * (1 - h) - ε) * f by linarith only [hcapL])
    linarith only [hh]
  have hη : η ≤ p * (1 - e) - s / (1 - f) := by
    have hh := (div_le_iff₀ hf').2 (show s ≤ (p * (1 - e) - η) * (1 - f) by linarith only [hcapR])
    linarith only [hh]
  let α := (1 - f) / (f * q * (1 - q))
  let β := f / ((1 - f) * p * (1 - p))
  have hα : 0 < α := div_pos hf' (mul_pos (mul_pos hf hq) hq')
  have hβ : 0 < β := div_pos hf (mul_pos (mul_pos hf' hp) hp')
  have hm : s ≤ p*q * (1 - s * (α + β)) := by
    have hpL := mul_le_mul_of_nonneg_left hε (mul_pos hf' hp).le
    have hpR := mul_le_mul_of_nonneg_left hη (mul_pos hf hq).le
    have hhL := mul_le_mul_of_nonneg_left eL (mul_pos (mul_pos hf' hp) hq).le
    have hhR := mul_le_mul_of_nonneg_left eR (mul_pos (mul_pos hf hq) hp).le
    have e : p*q * (1 - s * (α + β)) =
        f*q * (p*(1 - s / ((1-f)*(1-p))) - s/(1-f)) +
          (1-f)*p * (q*(1 - s / (f*(1-q))) - s/f) := by
      unfold α β
      field_simp
      ring
    linarith only [hpair, hpL, hpR, hhL, hhR, e]
  have hineq : s * (1 / (p*q) + α + β) ≤ 1 := by
    apply le_of_mul_le_mul_right _ (mul_pos hp hq)
    have e : (s * (1 / (p*q) + α + β)) * (p*q) = s + s*(α+β)*(p*q) := by field_simp; ring
    rw [e, one_mul]
    linarith only [hm]
  let u := Real.sqrt (p*q)
  let v := Real.sqrt ((1-p)*(1-q))
  have hu : 0 < u := Real.sqrt_pos.mpr (mul_pos hp hq)
  have hv : 0 < v := Real.sqrt_pos.mpr (mul_pos hp' hq')
  have hu₂ : u^2 = p*q := Real.sq_sqrt (mul_pos hp hq).le
  have hv₂ : v^2 = (1-p)*(1-q) := Real.sq_sqrt (mul_pos hp' hq').le
  obtain ⟨hcs₁, hcs₂⟩ := Nine.OppositeCorners.cs_poly hp.le hp₁.le hq.le hq₁.le
    (mul_pos hp' hq').le (le_refl (p*q)) (le_refl ((1-p)*(1-q)))
  have hcs₃ : (2*u*v)^2 ≤ (1 - p*q - (1-p)*(1-q))^2 := by
    calc
      (2*u*v)^2 = 4 * (u^2) * (v^2) := by ring
      _ ≤ _ := by rwa [hu₂, hv₂]
  have hsumsq : (u+v)^2 ≤ 1^2 := by
    have hc := le_of_sq_le_sq hcs₃ (by linarith only [hcs₁])
    nlinarith only [hc, hu₂, hv₂]
  have huv := le_of_sq_le_sq hsumsq (by norm_num)
  have hu' : 0 < 1-u := by linarith only [huv, hv]
  have hprod : α * β = (1/(u*v))^2 := by
    have huve : (u*v)^2 = (p*q)*((1-p)*(1-q)) := by rw [mul_pow, hu₂, hv₂]
    rw [div_pow, huve]
    unfold α β
    field_simp
  have hamp : 2 / (u*v) ≤ α + β := by
    apply le_of_sq_le_sq _ (add_pos hα hβ).le
    nlinarith only [hprod, sq_nonneg (α - β),
      show (2 / (u*v))^2 = 4 * (1/(u*v))^2 by ring]
  have hvu : v ≤ 1-u := by linarith only [huv]
  have hamp' : 2/(u*(1-u)) ≤ α+β :=
    (div_le_div_of_nonneg_left (by norm_num) (mul_pos hu hv) (mul_le_mul_of_nonneg_left hvu hu.le)).trans hamp
  have ht : s * (1/u^2 + 2/(u*(1-u))) ≤ 1 := by
    rw [hu₂]
    have hc : 1 / (p*q) + 2/(u*(1-u)) ≤ 1 / (p*q) + α + β := by linarith only [hamp']
    exact (mul_le_mul_of_nonneg_left hc hs.le).trans hineq
  have hratio : s * (1+u) ≤ u^2*(1-u) := by
    have hh := mul_le_mul_of_nonneg_right ht (mul_pos (sq_pos_of_pos hu) hu').le
    have he : (s * (1/u^2 + 2/(u*(1-u)))) * (u^2*(1-u)) = s * (1 + u) := by
      field_simp
      ring
    simpa only [he, one_mul] using hh
  have hg : s * ((1-u) + (1-u) - (1-u)*(1-u)) ≤ (1-u)*(1-u)*(1-(1-u))*(1-(1-u)) := by
    have hh := mul_le_mul_of_nonneg_right hratio hu'.le
    linarith only [hh]
  exact inCellV_bound_scalar hu' (by linarith) hu' (by linarith) (by simpa only [mul_assoc] using hg)

/-- Two distinct free points of a competitive seven-contact configuration
cannot occupy the two opposite upper caps. -/
theorem opposite_upper_caps_false {a h b c d e f : ℝ} {X Y Z : Point}
    (hA : SevenAnchors a h b c d e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sevenConfig a h b c d e f X Y Z))
    {i j : Fin 10} (hi : 7 ≤ i.val) (hj : 7 ≤ j.val) (hij : i ≠ j)
    (hiSq : InOpenSquare (sevenConfig a h b c d e f X Y Z i))
    (hjSq : InOpenSquare (sevenConfig a h b c d e f X Y Z j))
    (hiCap : InTriangle (sevenConfig a h b c d e f X Y Z i) (0,h) (f,1) (0,1))
    (hjCap : InTriangle (sevenConfig a h b c d e f X Y Z j) (f,1) (1,e) (1,1)) :
    False := by
  let P := sevenConfig a h b c d e f X Y Z
  let U := P i
  let V := P j
  obtain ⟨⟨ha, hah, hh, hb, hbc, hc, hd, hde, he, hbf, hfc⟩, _, _⟩ := hA
  have hf : 0 < f := hb.trans_le hbf
  have hf₁ : f < 1 := hfc.trans_lt hc
  have hf' : 0 < 1 - f := sub_pos.mpr hf₁
  let p := (V.1-f)/(1-f)
  let q := (f-U.1)/f
  let ε := 1-U.2
  let η := 1-V.2
  have hUF : U.1 < f := by
    have hu : 0 < sarea (0,h) (f,1) U := hiCap.1
    unfold sarea at hu
    have hp := mul_pos hf (sub_pos.mpr hiSq.2.2.2)
    have ht : 0 < (1-h)*(f-U.1) := by
      change 0 < f * (1-U.2) at hp
      nlinarith only [hu, hp]
    exact sub_pos.mp (pos_of_mul_pos_right ht (sub_pos.mpr hh).le)
  have hFV : f < V.1 := by
    have hv : 0 < sarea (f,1) (1,e) V := hjCap.1
    unfold sarea at hv
    have hp : 0 < (1-f) * (1-V.2) := mul_pos hf' (sub_pos.mpr hjSq.2.2.2)
    have ht : 0 < (1-e)*(V.1-f) := by nlinarith only [hv, hp]
    exact sub_pos.mp (pos_of_mul_pos_right ht (sub_pos.mpr he).le)
  have hp : 0 < p := div_pos (sub_pos.mpr hFV) hf'
  have hq : 0 < q := div_pos (sub_pos.mpr hUF) hf
  have hp₁ : p < 1 := (div_lt_one hf').2 (by linarith [hjSq.2.1])
  have hq₁ : q < 1 := (div_lt_one hf).2 (by linarith [hiSq.1])
  have hpDef : (1-f)*p = V.1-f := by dsimp [p]; field_simp
  have hqDef : f*q = f-U.1 := by dsimp [q]; field_simp
  have hiNe (k : Fin 10) (hk : k.val < 7) : k ≠ i := fun h => by rw [h] at hk; omega
  have hjNe (k : Fin 10) (hk : k.val < 7) : k ≠ j := fun h => by rw [h] at hk; omega
  have t0 : (0 : ℝ) < 93 / 2000 := by norm_num
  have hAH := sarea_ge_of_le_min_of_pos t0 hmin 1 0 i
    (show 0 < sarea (0,h) (0,a) U by
      rw [show sarea (0,h) (0,a) U = (h-a)*U.1 by unfold sarea; ring]
      exact mul_pos (sub_pos.mpr hah) hiSq.1)
    (by decide) (hiNe 0 (by decide)) (hiNe 1 (by decide))
  have hDE := sarea_ge_of_le_min_of_pos t0 hmin 4 5 j
    (show 0 < sarea (1,d) (1,e) V by
      rw [show sarea (1,d) (1,e) V = (e-d)*(1-V.1) by unfold sarea; ring]
      exact mul_pos (sub_pos.mpr hde) (sub_pos.mpr hjSq.2.1))
    (by decide) (hjNe 5 (by decide)) (hjNe 4 (by decide))
  change 2 * (93 / 2000) ≤ sarea (0,h) (0,a) U at hAH
  change 2 * (93 / 2000) ≤ sarea (1,d) (1,e) V at hDE
  unfold sarea at hAH hDE
  have hleft : (93 / 1000 : ℝ) ≤ f*(1-q)*h := by
    have hm : 0 ≤ a * U.1 := mul_nonneg ha.le hiSq.1.le
    have he := congrArg (h * ·) hqDef
    linarith only [hAH, hm, he]
  have hright : (93 / 1000 : ℝ) ≤ (1-f)*(1-p)*e := by
    have hm : 0 ≤ d * (1-V.1) := mul_nonneg hd.le (sub_nonneg.mpr hjSq.2.1.le)
    have he := congrArg (e * ·) hpDef
    linarith only [hDE, hm, he]
  have hHF := sarea_ge_of_le_min_of_pos t0 hmin 1 6 i hiCap.1
    (by decide) (hiNe 6 (by decide)) (hiNe 1 (by decide))
  have hFE := sarea_ge_of_le_min_of_pos t0 hmin 6 5 j hjCap.1
    (by decide) (hjNe 5 (by decide)) (hjNe 6 (by decide))
  change 2 * (93 / 2000) ≤ sarea (0,h) (f,1) U at hHF
  change 2 * (93 / 2000) ≤ sarea (f,1) (1,e) V at hFE
  unfold sarea at hHF hFE
  have hcapL : (93 / 1000 : ℝ) ≤ f*(q*(1-h)-ε) := by
    dsimp [ε]
    linarith only [hHF, congrArg ((1-h) * ·) hqDef]
  have hcapR : (93 / 1000 : ℝ) ≤ (1-f)*(p*(1-e)-η) := by
    dsimp [η]
    linarith only [hFE, congrArg ((1-e) * ·) hpDef]
  have hFXY : sarea (f,1) U V = f*q*η + (1-f)*p*ε := by
    rw [hpDef, hqDef]
    unfold sarea ε η
    ring
  have hpair := sarea_ge_of_le_min_of_pos t0 hmin 6 i j
    (show 0 < sarea (f,1) U V by
      rw [hFXY]
      exact add_pos (mul_pos (mul_pos hf hq) (sub_pos.mpr hjSq.2.2.2))
        (mul_pos (mul_pos hf' hp) (sub_pos.mpr hiSq.2.2.2)))
    (hiNe 6 (by decide)) hij (hjNe 6 (by decide))
  change 2 * (93 / 2000) ≤ sarea (f,1) U V at hpair
  rw [hFXY] at hpair
  have hbound := opposite_cap_scalar (by norm_num) hp hp₁ hq hq₁ hf hf₁
    hleft hright hcapL hcapR (by linarith only [hpair])
  have hs : Real.sqrt 5 < 123/55 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith only [hbound, hs]

/-- The labels of the three free points in the canonical configuration. -/
abbrev freeIndex (j : Fin 3) : Fin 10 := Fin.natAdd 7 j

/-- The counts in the two opposite upper caps leave at most two points in
one cap and none in the other. The remaining free points are in the
anchor heptagon by `free_placement`. -/
theorem upper_cap_counts {a h b c d e f : ℝ} {X Y Z : Point}
    (hA : SevenAnchors a h b c d e f) (hX : InOpenSquare X) (hY : InOpenSquare Y) (hZ : InOpenSquare Z)
    (hmin : 93 / 2000 ≤ minTriangleArea (sevenConfig a h b c d e f X Y Z)) :
    let P := sevenConfig a h b c d e f X Y Z
    let L := {j : Fin 3 | InTriangle (P (freeIndex j)) (0,h) (f,1) (0,1)}
    let R := {j : Fin 3 | InTriangle (P (freeIndex j)) (f,1) (1,e) (1,1)}
    L.ncard ≤ 2 ∧ R.ncard ≤ 2 ∧ (L = ∅ ∨ R = ∅) := by
  classical
  dsimp only
  let P := sevenConfig a h b c d e f X Y Z
  let L : Set (Fin 3) := {j | InTriangle (P (freeIndex j)) (0,h) (f,1) (0,1)}
  let R : Set (Fin 3) := {j | InTriangle (P (freeIndex j)) (f,1) (1,e) (1,1)}
  change L.ncard ≤ 2 ∧ R.ncard ≤ 2 ∧ (L = ∅ ∨ R = ∅)
  have not_all (S : Set (Fin 3)) (hn : S ≠ Set.univ) : S.ncard ≤ 2 := by
    have he := Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hn) (Set.toFinite _)
    rw [Set.ncard_univ, Nat.card_fin] at he
    omega
  have hL : L ≠ Set.univ := by
    intro he
    have each (j : Fin 3) : j ∈ L := he ▸ Set.mem_univ j
    exact not_all_in_left_upper_cap hA hmin (each 0) (each 1) (each 2)
  have hR : R ≠ Set.univ := by
    intro he
    have each (j : Fin 3) : j ∈ R := he ▸ Set.mem_univ j
    exact not_all_in_right_upper_cap hA hmin (each 0) (each 1) (each 2)
  refine ⟨not_all L hL, not_all R hR, ?_⟩
  by_cases hLe : L = ∅
  · exact Or.inl hLe
  · right
    by_contra hRe
    obtain ⟨i, hi⟩ := Set.nonempty_iff_ne_empty.mpr hLe
    obtain ⟨j, hj⟩ := Set.nonempty_iff_ne_empty.mpr hRe
    have hin (k : Fin 3) : InOpenSquare (P (freeIndex k)) := by
      fin_cases k
      · exact hX
      · exact hY
      · exact hZ
    have hfree (k : Fin 3) : 7 ≤ (freeIndex k).val := by fin_cases k <;> decide
    have hij : i ≠ j := by
      intro he
      subst j
      obtain ⟨⟨_, _, hh, hb, _, hc, _, _, he, hbf, hfc⟩, _, _⟩ := hA
      have hf : 0 < f := hb.trans_le hbf
      have hf₁ : f < 1 := hfc.trans_lt hc
      let U := P (freeIndex i)
      have hleft : 0 < sarea (0,h) (f,1) U := hi.1
      have hright : 0 < sarea (f,1) (1,e) U := hj.1
      have hlow : 0 < 1-U.2 := sub_pos.mpr (hin i).2.2.2
      unfold sarea at hleft hright
      have hleft' : 0 < (1-h)*(f-U.1) := by
        nlinarith only [hleft, mul_pos hf hlow]
      have hright' : 0 < (1-e)*(U.1-f) := by
        nlinarith only [hright, mul_pos (sub_pos.mpr hf₁) hlow]
      have hp := pos_of_mul_pos_right hleft' (sub_nonneg.mpr hh.le)
      have hq := pos_of_mul_pos_right hright' (sub_nonneg.mpr he.le)
      linarith only [hp, hq]
    exact opposite_upper_caps_false hA hmin (hfree i) (hfree j)
      ((Fin.natAdd_injective 3 7).ne hij) (hin i) (hin j) hi hj

end Heilbronn.Ten.SevenBoundary
