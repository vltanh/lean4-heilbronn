module

public import Heilbronn.Common.Config

/-!
# The four-vertex lower hull for the three/one split

The bottom strip and the pair clearances exclude a triangular hull and
both single-chain quadrilateral orders.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.Corners.U3ThreeSide

local notation "σ" => ((93 : ℝ) / 1000)
local notation "A" => ((0, 0) : Point)
local notation "B" => ((0, 1) : Point)
local notation "C" => ((1, 1) : Point)

/-- A point in the lower strip with its diagonal clearance. -/
structure StripPoint (P : Point) : Prop where
  y_nonneg : 0 ≤ P.2
  y_le : P.2 ≤ 307 / 1000
  right : P.1 ≤ 1
  diagonal : P.2 + σ ≤ P.1

/-- An increasing pair in the bottom-strip antichain. -/
structure OrderedPair (U V : Point) : Prop where
  gap : σ ≤ V.1 - U.1
  atB : σ ≤ sarea B U V
  atC : σ ≤ sarea C U V

/-- The order where both intermediate vertices lie below the endpoint chord
would require more height than the strip provides. -/
theorem below_chain_false {U V W : Point}
    (hU : StripPoint U) (hW : StripPoint W)
    (hUV : OrderedPair U V) (hVW : OrderedPair V W)
    (h₁ : σ ≤ sarea A U V) (h₂ : σ ≤ sarea U V W) : False := by
  let d := V.1 - U.1
  let D := W.1
  have hU0 : 0 ≤ U.1 := by linarith only [hU.y_nonneg, hU.diagonal]
  have d0 : 0 ≤ d := by dsimp [d]; linarith only [hUV.gap]
  have D0 : 0 < D := by dsimp [D]; linarith only [hU0, hUV.gap, hVW.gap]
  have hDU : 0 ≤ D - U.1 := by dsimp [D]; linarith only [hUV.gap, hVW.gap]
  have h31 : sarea A U W ≤ U.1 * (307 / 1000) := by
    have e : sarea A U W = U.1 * W.2 - W.1 * U.2 := by unfold sarea; ring
    rw [e]
    linarith only [mul_le_mul_of_nonneg_left hW.y_le hU0, mul_nonneg D0.le hU.y_nonneg]
  have interp : d * sarea A U W = (D - U.1) * sarea A U V + U.1 * sarea U V W := by
    unfold d D sarea
    ring
  have height : σ * D ≤ (307 / 1000) * (d * U.1) := by
    linarith only [interp, mul_le_mul_of_nonneg_left h₁ hDU, mul_le_mul_of_nonneg_left h₂ hU0,
      mul_le_mul_of_nonneg_left h31 d0]
  have hSum : U.1 + d ≤ D := by dsimp [d, D]; linarith only [hVW.gap]
  have hprod : 4 * (d * U.1) ≤ D := by
    have hbound : (U.1 + d) ^ 2 ≤ D ^ 2 :=
      pow_le_pow_left₀ (add_nonneg hU0 d0) hSum 2
    nlinarith only [hbound, sq_nonneg (U.1 - d),
      mul_nonneg D0.le (sub_nonneg.mpr (show D ≤ 1 from hW.right))]
  linarith only [height, hprod, D0]

/-- The order where both intermediate vertices lie above the endpoint chord
violates the two clearances with B. -/
theorem above_chain_false {U V W : Point}
    (hU : StripPoint U) (hW : StripPoint W)
    (hUV : OrderedPair U V) (hVW : OrderedPair V W)
    (h₁ : σ ≤ -sarea A U V) (h₃ : σ ≤ -sarea U V W) :
    False := by
  let d := V.1 - U.1
  let e := W.1 - V.1
  let ab := V.1 * U.2 - U.1 * V.2
  let bc := W.1 * V.2 - V.1 * W.2
  have d0 : 0 ≤ d := by dsimp [d]; linarith only [hUV.gap]
  have e0 : 0 ≤ e := by dsimp [e]; linarith only [hVW.gap]
  have U0 : 0 ≤ U.1 := by linarith only [hU.y_nonneg, hU.diagonal]
  have V0 : 0 < V.1 := by linarith only [hUV.gap, U0]
  have W0 : 0 < W.1 := by linarith only [hVW.gap, V0]
  have ab0 : σ ≤ ab := by unfold ab; unfold sarea at h₁; linarith only [h₁]
  have abc : V.1 * (-sarea U V W) = d * bc - e * ab := by unfold d e bc ab sarea; ring
  have hb : σ * W.1 ≤ d * bc := by
    linarith only [abc, mul_le_mul_of_nonneg_left h₃ V0.le, mul_le_mul_of_nonneg_left ab0 e0,
      (show W.1 = V.1 + e by unfold e; ring)]
  have hbc : σ ≤ d * V.2 := by
    apply le_of_mul_le_mul_right _ W0
    have hp := mul_nonneg d0 (mul_nonneg V0.le hW.y_nonneg)
    unfold bc at hb
    linarith only [hb, hp]
  have hab : σ ≤ d * U.2 := by
    apply le_of_mul_le_mul_right _ V0
    unfold ab at ab0
    have hi := mul_le_mul_of_nonneg_left ab0 d0
    have hj := mul_le_mul_of_nonneg_left hbc U0
    have e : V.1 = U.1 + d := by unfold d; ring
    linarith only [hi, hj, congrArg (fun x : ℝ => σ * x) e]
  have he : sarea B V W = e - bc := by unfold e bc sarea; ring
  have hBE := hVW.atB
  rw [he] at hBE
  have hdc : d * (U.2 + σ) ≤ d * U.1 :=
    mul_le_mul_of_nonneg_left hU.diagonal d0
  have dσ : 0 ≤ d - σ := by dsimp [d]; linarith only [hUV.gap]
  have hquadratic : d ^ 2 + (2 * σ - 1) * d + 2 * σ ≤ 0 := by
    have hD : d * e = d * W.1 - d * U.1 - d ^ 2 := by unfold d e; ring
    linarith only [hb, mul_le_mul_of_nonneg_left hBE d0, hD, hdc, hab,
      mul_le_mul_of_nonneg_left hW.right dσ]
  nlinarith only [hquadratic, sq_nonneg (d + (2 * σ - 1) / 2)]


/-- An interior lower point cannot lie in the triangle of A and the other
two lower points. The signed clockwise case uses the B and C clearances
with the barycentric weights scaled by the hull determinant. -/
theorem triangular_hull_false {U V M : Point}
    (hU : StripPoint U) (hV : StripPoint V) (hUV : OrderedPair U V)
    (hM : InsideTriangle M A U V) (hm : (93 / 2000 : ℝ) ≤ minTriangleArea ![A, U, V, M])
    (hMorder : OrderedPair U M ∨ OrderedPair M U) : False := by
  have hxU : 0 ≤ U.1 := by linarith only [hU.y_nonneg, hU.diagonal]
  have hxV : 0 ≤ V.1 := by linarith only [hUV.gap, hxU]
  have haux {i j k : Fin 4} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
      (h : 0 < sarea (![A,U,V,M] i) (![A,U,V,M] j) (![A,U,V,M] k)) :
      σ ≤ sarea (![A,U,V,M] i) (![A,U,V,M] j) (![A,U,V,M] k) := by
    have hh := sarea_ge_of_le_min_of_pos (by norm_num) hm i j k h hij hjk hik
    linarith only [hh]
  rcases hM with h | h
  · have h1 := haux (i := 0) (j := 1) (k := 3) (by decide) (by decide) (by decide) h.1
    have h2 := haux (i := 1) (j := 2) (k := 3) (by decide) (by decide) (by decide) h.2.1
    have h3 := haux (i := 2) (j := 0) (k := 3) (by decide) (by decide) (by decide) h.2.2
    change σ ≤ sarea A U M at h1
    change σ ≤ sarea U V M at h2
    change σ ≤ sarea V A M at h3
    have eq := sarea_add_sarea_add_sarea A U V M
    have hdet : sarea A U V ≤ (1 - σ) * (307 / 1000) := by
      have hc1 := mul_le_mul hV.y_le (show U.1 ≤ 1 - σ by linarith only [hUV.gap, hV.right])
        hxU (by norm_num : 0 ≤ (307 / 1000 : ℝ))
      unfold sarea
      simp only [sub_zero]
      nlinarith only [hc1, mul_nonneg hxV hU.y_nonneg]
    linarith only [h1, h2, h3, eq, hdet]
  · let D := sarea A V U
    let α := sarea V U M
    let β := sarea A V M
    let γ := sarea U A M
    have hα : σ ≤ α := haux (i := 2) (j := 1) (k := 3) (by decide) (by decide) (by decide) h.2.1
    have hβ : σ ≤ β := haux (i := 0) (j := 2) (k := 3) (by decide) (by decide) (by decide) h.1
    have hγ : σ ≤ γ := haux (i := 1) (j := 0) (k := 3) (by decide) (by decide) (by decide) h.2.2
    have eq : α + β + γ = D := by
      unfold α β γ D
      linarith only [sarea_add_sarea_add_sarea A V U M]
    have D0 : 0 ≤ D := by linarith only [hα, hβ, hγ, eq]
    have hrem : 0 ≤ D - 2 * σ := by linarith only [hα, hβ, hγ, eq]
    have hheight : D ≤ U.2 := by
      have hh : D = V.1 * U.2 - U.1 * V.2 := by unfold D sarea; ring
      rw [hh]
      linarith only [mul_le_mul_of_nonneg_right hV.right hU.y_nonneg, mul_nonneg hxU hV.y_nonneg]
    have hdiag : D + σ ≤ U.1 := by linarith only [hheight, hU.diagonal]
    have hB : sarea B U V = V.1 - U.1 - D := by unfold D sarea; ring
    have hBbound : sarea B U V ≤ 1 - U.1 - D := by rw [hB]; linarith only [hV.right]
    have hl : σ ≤ 1 - U.1 - D := hUV.atB.trans hBbound
    rcases hMorder with hUM | hMU
    · have hlin : D * sarea B U M = γ * sarea B U V - α * U.1 := by
        unfold D γ α sarea
        ring
      have hupper : D * σ ≤ (D - 2 * σ) * (1 - 2 * D - σ) - σ * (D + σ) := by
        have a := mul_le_mul_of_nonneg_left hBbound (show 0 ≤ γ by linarith only [hγ])
        have b := mul_le_mul_of_nonneg_right
          (show γ ≤ D - 2 * σ by linarith only [hα, hβ, eq])
          (show 0 ≤ 1 - U.1 - D by linarith only [hl])
        have c := mul_le_mul_of_nonneg_left
          (show 1 - U.1 - D ≤ 1 - 2 * D - σ by linarith only [hdiag]) hrem
        have e := mul_le_mul hα hdiag (by linarith only [D0]) (by linarith only [hα])
        linarith only [mul_le_mul_of_nonneg_left hUM.atB D0, hlin, a, b, c, e]
      nlinarith only [hupper, sq_nonneg (D - (1 + σ) / 4)]
    · have hlin : D * sarea C M U = α * (U.1 - U.2) - γ * sarea C U V := by
        unfold D γ α sarea
        ring
      have hupper : D * σ ≤ (D - 2 * σ) * (1 - 2 * D - σ) - σ ^ 2 := by
        have a := mul_le_mul_of_nonneg_right
          (show α ≤ D - 2 * σ by linarith only [hβ, hγ, eq])
          (show 0 ≤ U.1 - U.2 by linarith only [hU.diagonal])
        have b := mul_le_mul_of_nonneg_left
          (show U.1 - U.2 ≤ 1 - 2 * D - σ by linarith only [hl, hheight]) hrem
        have c := mul_le_mul hγ hUV.atC (by norm_num : (0 : ℝ) ≤ σ) (by linarith only [hγ])
        linarith only [mul_le_mul_of_nonneg_left hMU.atC D0, hlin, a, b, c]
      nlinarith only [hupper, sq_nonneg (D - (1 + 2 * σ) / 4)]


private theorem directed_floor {q : ℝ} (h : σ ≤ |q|) :
    σ ≤ q ∨ σ ≤ -q := by
  rcases le_total 0 q with h₀ | h₀
  · exact Or.inl (abs_of_nonneg h₀ ▸ h)
  · exact Or.inr (abs_of_nonpos h₀ ▸ h)

/-- After the hull exclusions, one intermediate vertex is above the chord
and the other is below. Their orientation with A is also fixed. -/
theorem opposite_chains {U V W : Point}
    (hU : StripPoint U) (hV : StripPoint V) (hW : StripPoint W)
    (hUV : OrderedPair U V) (hUW : OrderedPair U W) (hVW : OrderedPair V W)
    (hm : (93 / 2000 : ℝ) ≤ minTriangleArea ![A, U, V, W]) :
    (σ ≤ -sarea A U W ∧ σ ≤ sarea A V W ∧ σ ≤ -sarea A U V) ∨
      (σ ≤ -sarea A V W ∧ σ ≤ sarea A U W ∧ σ ≤ -sarea A V U) := by
  let p := sarea A U V
  let q := sarea A U W
  let r := sarea A V W
  let s := sarea U V W
  have floor (i j k : Fin 4) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
      σ ≤ |sarea (![A,U,V,W] i) (![A,U,V,W] j) (![A,U,V,W] k)| := by
    have h := two_le_abs (area_of_le_min hm i j k hij hjk hik)
    linarith only [h]
  have hp : σ ≤ |p| := floor 0 1 2 (by decide) (by decide) (by decide)
  have hq : σ ≤ |q| := floor 0 1 3 (by decide) (by decide) (by decide)
  have hr : σ ≤ |r| := floor 0 2 3 (by decide) (by decide) (by decide)
  have hs : σ ≤ |s| := floor 1 2 3 (by decide) (by decide) (by decide)
  have U0 : 0 < U.1 := by linarith only [hU.y_nonneg, hU.diagonal]
  have V0 : 0 < V.1 := by linarith only [U0, hUV.gap]
  have W0 : 0 < W.1 := by linarith only [V0, hVW.gap]
  have d0 : 0 < V.1 - U.1 := by linarith only [hUV.gap]
  have D0 : 0 < W.1 - U.1 := by linarith only [hUW.gap]
  have eq : (V.1 - U.1) * q = (W.1 - U.1) * p + U.1 * s := by
    unfold p q s sarea
    ring
  have eq' : W.1 * p = V.1 * q - U.1 * r := by
    unfold p q r sarea
    ring
  have cycle₂ (a b c : Point) : sarea c a b = sarea a b c :=
    (sarea_cycle b c a).trans (sarea_cycle a b c)
  have npos : ¬ (0 < q ∧ p ≤ 0 ∧ s ≤ 0) := by
    rintro ⟨hq, hp, hs⟩
    linarith only [eq, mul_pos d0 hq, mul_nonpos_of_nonneg_of_nonpos D0.le hp,
      mul_nonpos_of_nonneg_of_nonpos U0.le hs]
  have nneg : ¬ (q < 0 ∧ 0 ≤ p ∧ 0 ≤ s) := by
    rintro ⟨hq, hp, hs⟩
    linarith only [eq, mul_neg_of_pos_of_neg d0 hq, mul_nonneg D0.le hp, mul_nonneg U0.le hs]
  have hminU : (93 / 2000 : ℝ) ≤ minTriangleArea ![A, V, W, U] :=
    min_sub hm _ ![0, 2, 3, 1] (by decide) (by decide) (fun i => by fin_cases i <;> rfl)
  have hminV : (93 / 2000 : ℝ) ≤ minTriangleArea ![A, U, W, V] :=
    min_sub hm _ ![0, 1, 3, 2] (by decide) (by decide) (fun i => by fin_cases i <;> rfl)
  rcases directed_floor hq with hq | hq <;> rcases directed_floor hr with hr | hr
  · have q0 : 0 < q := by linarith only [hq]
    have r0 : 0 < r := by linarith only [hr]
    rcases directed_floor hp with hp | hp <;> rcases directed_floor hs with hs | hs
    · exact (below_chain_false hU hW hUV hVW hp hs).elim
    · have hM : InTriangle V A U W := by
        refine ⟨by linarith only [hp], ?_, ?_⟩
        · rw [sarea_swap₂₃ U V W]; linarith only [hs]
        · rw [cycle₂ A V W]
          exact r0
      exact (triangular_hull_false hU hW hUW (Or.inl hM) hminV (Or.inl hUV)).elim
    · have hM : InTriangle U A V W := by
        refine ⟨?_, ?_, ?_⟩
        · rw [sarea_swap₂₃ A U V]; linarith only [hp]
        · rw [sarea_cycle U V W]; linarith only [hs]
        · rw [cycle₂ A U W]
          exact q0
      exact (triangular_hull_false hV hW hVW (Or.inl hM) hminU (Or.inr hUV)).elim
    · exact (npos ⟨q0, by linarith only [hp], by linarith only [hs]⟩).elim
  · have hprod : 0 < W.1 * p := by
      rw [eq']
      have hu := mul_neg_of_pos_of_neg U0 (show r < 0 by linarith only [hr])
      have hv := mul_pos V0 (show 0 < q by linarith only [hq])
      linarith only [hu, hv]
    have p0 : 0 < p := by
      by_contra! hn
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos W0.le hn)) hprod
    have hf : σ ≤ -sarea A V U := by
      rw [sarea_swap₂₃ A U V, neg_neg]
      exact (directed_floor hp).resolve_right (by intro h; linarith only [p0, h])
    exact Or.inr ⟨hr, hq, hf⟩
  · have hprod : W.1 * p < 0 := by
      rw [eq']
      have hv := mul_neg_of_pos_of_neg V0 (show q < 0 by linarith only [hq])
      have hu := mul_pos U0 (show 0 < r by linarith only [hr])
      linarith only [hu, hv]
    have p0 : p < 0 := by
      by_contra! hn
      exact (not_lt_of_ge (mul_nonneg W0.le hn)) hprod
    exact Or.inl ⟨hq, hr, (directed_floor hp).resolve_left (by intro h; linarith only [p0, h])⟩
  · have q0 : q < 0 := by linarith only [hq]
    rcases directed_floor hp with hp | hp <;> rcases directed_floor hs with hs | hs
    · exact (nneg ⟨q0, by linarith only [hp], by linarith only [hs]⟩).elim
    · have hM : InTriangle U A W V := by
        refine ⟨?_, ?_, ?_⟩
        · rw [sarea_swap₂₃ A U W]; linarith only [hq]
        · rw [sarea_swap₁₃ U V W]; linarith only [hs]
        · rw [cycle₂ A U V]; linarith only [hp]
      exact (triangular_hull_false hV hW hVW (Or.inr hM) hminU (Or.inr hUV)).elim
    · have hM : InTriangle V A W U := by
        refine ⟨?_, ?_, ?_⟩
        · rw [sarea_swap₂₃ A V W]; linarith only [hr]
        · rw [cycle₂ U V W]; linarith only [hs]
        · rw [sarea_swap₁₂ A U V]; linarith only [hp]
      exact (triangular_hull_false hU hW hUW (Or.inr hM) hminV (Or.inl hUV)).elim
    · exact (above_chain_false hU hW hUV hVW hp hs).elim

end Heilbronn.Ten.Corners.U3ThreeSide
