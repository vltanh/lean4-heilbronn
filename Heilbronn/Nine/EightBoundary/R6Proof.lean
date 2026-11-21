module
public import Heilbronn.Nine.EightBoundary.BoundaryBounds
/-! # A geometric exclusion of radial class R6

The seven oriented triangle bounds reduce to a four-variable domain:
`7/50 ≤ u,v ≤ 43/192`, `2u ≤ X ≤ 43/64-u`, `2v ≤ Y ≤ 43/64-v`,
where `u = (7/64)/(h-a)`, `v = (7/64)/(f-g)`, `X = 1-x`, `Y = y`.
Eliminating the two boundary offsets bounds the remaining oriented area
by `phi u X v Y`. Monotonicity first in each gap reciprocal, then along
the upper edges of the domain, reduces its maximum to `X = 2u`, `Y = 2v`.
The resulting two-variable function increases to an endpoint value
`3427/36864 < 7/64`.

This follows `archive/nine/proof/R6_BOUND.md`. Exact difference identities
prove monotonicity in place of derivatives and compact maximization. All
inequalities use ordinary real arithmetic; there are no certificate rows,
subdivision trees or polynomial-certificate checks.
-/

@[expose] public section
noncomputable section
namespace Heilbronn.Nine.EightBoundary

private abbrev S : ℝ := 7 / 64
private abbrev M : ℝ := 7 / 50
private abbrev Q : ℝ := 43 / 192

private def phi (u X v Y : ℝ) : ℝ :=
  X * Y - ((S + Y * (S / v - 1 + u + X)) * (S + X * (S / u - 1 + v + Y))) /
    ((1 - X) * (1 - Y))

private def Domain (u X : ℝ) : Prop := M ≤ u ∧ u ≤ Q ∧ 2 * u ≤ X ∧ X ≤ 3 * Q - u

private theorem dom_bounds {u X : ℝ} (h : Domain u X) :
    0 < u ∧ 0 < X ∧ X < 3 / 5 ∧ X < 1 ∧ 3 * S ≤ 1 - u - X := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  dsimp [M, Q, S] at *
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [h₁, h₂, h₃, h₄]

private theorem reciprocal_bound {v Y : ℝ} (h : Domain v Y) :
    3 / (2 * Q) ≤ 1 / v + 1 / Y := by
  obtain ⟨hv, hY, -, -, -⟩ := dom_bounds h
  have hYq : Y ≤ 3 * Q - v := h.2.2.2
  have hd : 0 < 3 * Q - v := hY.trans_le hYq
  have h₁ : 1 / (3 * Q - v) ≤ 1 / Y := one_div_le_one_div_of_le hY hYq
  have h₂ : 3 / (2 * Q) ≤ 1 / v + 1 / (3 * Q - v) := by
    have hid : 1 / v + 1 / (3 * Q - v) = 3 * Q / (v * (3 * Q - v)) := by
      norm_num [Q] at hd ⊢
      field_simp (disch := linarith); ring
    rw [hid]
    apply (le_div_iff₀ (mul_pos hv hd)).2
    norm_num [Q]
    have hmul := mul_nonneg (sub_nonneg.2 h.2.1)
      (show 0 ≤ 2 * Q - v by have hvq := h.2.1; norm_num [Q] at *; linarith only [hvq])
    norm_num [Q] at *
    nlinarith only [hmul]
  linarith only [h₁, h₂]

private theorem phi_increasing {u r X v Y : ℝ} (hu : Domain u X)
    (hr : Domain r X) (hv : Domain v Y) (hur : u ≤ r) :
    phi u X v Y ≤ phi r X v Y := by
  obtain ⟨hu0, hX0, -, hX1, hbar⟩ := dom_bounds hu
  obtain ⟨hr0, -, -, -, -⟩ := dom_bounds hr
  obtain ⟨hv0, hY0, -, hY1, hb⟩ := dom_bounds hv
  have hur0 : 0 < u * r := mul_pos hu0 hr0
  have hurM : M ^ 2 ≤ u * r := by
    have h := (mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ M) hu.1).trans
      (mul_le_mul_of_nonneg_left hur hu0.le)
    nlinarith only [h]
  have hprod : u * r ≤ X ^ 2 / 4 := by
    have := mul_le_mul hu.2.2.1 hr.2.2.1 (by positivity) hX0.le
    nlinarith only [this]
  have hXm : 3 * M / 2 ≤ X - u * r / X := by
    have hdiv : u * r / X ≤ X - 3 * M / 2 := by
      apply (div_le_iff₀ hX0).2
      have h₁ := mul_nonneg (show 0 ≤ X - 2 * M by linarith only [hu.1, hu.2.2.1]) hX0.le
      norm_num [M] at *
      nlinarith only [hprod, h₁]
    linarith only [hdiv]
  have hbpos : 0 < 1 - v - Y := lt_of_lt_of_le (by norm_num) hb
  have hK : 0 < S ^ 2 * (1 / Y + 1 / v) - S + S * (X - u * r / X) + u * r * (1 - v - Y) := by
    have h₁ := mul_le_mul_of_nonneg_left (reciprocal_bound hv) (sq_nonneg S)
    have h₂ := mul_le_mul_of_nonneg_left hXm (show 0 ≤ S by norm_num)
    have h₃ : M ^ 2 * (3 * S) ≤ u * r * (1 - v - Y) :=
      mul_le_mul hurM hb (by norm_num) hur0.le
    norm_num [S, M, Q] at *
    linarith only [h₁, h₂, h₃]
  have hid : phi r X v Y - phi u X v Y =
      (r - u) * X * Y /
        (u * r * (1 - X) * (1 - Y)) *
        (S ^ 2 * (1 / Y + 1 / v) - S + S * (X - u * r / X) + u * r * (1 - v - Y)) := by
    dsimp [phi]
    field_simp [hu0.ne', hr0.ne', hv0.ne', hX0.ne', hY0.ne',
      (sub_pos.2 hX1).ne', (sub_pos.2 hY1).ne']
    ring
  have hn : 0 ≤ phi r X v Y - phi u X v Y := by
    rw [hid]
    exact mul_nonneg (div_nonneg (by positivity) (by positivity)) hK.le
  linarith only [hn]


private theorem phi_upper_edge {u v Y : ℝ} (hu : M ≤ u) (huq : u ≤ Q)
    (hv : Domain v Y) : phi u (3 * Q - u) v Y ≤ phi Q (2 * Q) v Y := by
  obtain ⟨hv0, hY0, hY3, hY1, hb⟩ := dom_bounds hv
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num : (0 : ℝ) < M) hu
  have hYbound : Y ≤ 851 / 1600 := by
    have h₁ := hv.1
    have h₂ := hv.2.2.2
    norm_num [Q, M] at *
    linarith only [h₁, h₂]
  let rho := (S + Y * (S / v - 3 * S)) / (1 - Y)
  let C := S * (1 - 3 * S) * (Q + u + 3 * S) / (Q * u)
  have hrho : 3 * S ≤ rho := by
    dsimp [rho]
    apply (le_div_iff₀ (sub_pos.2 hY1)).2
    have hYv := (le_div_iff₀ hv0).2 hv.2.2.1
    have hid : Y * (S / v) = S * (Y / v) := by ring
    have hid' : S + Y * (S / v - 3 * S) = S + S * (Y / v) - 3 * S * Y := by rw [mul_sub, hid]; ring
    rw [hid']
    norm_num [S] at *
    linarith only [hYv]
  have hC : 9 / 8 ≤ C := by
    dsimp [C]
    apply (le_div_iff₀ (by positivity : 0 < Q * u)).2
    norm_num [S, Q] at *
    nlinarith only [huq]
  have hbhi : 1 - v - Y ≤ 29 / 50 := by
    have hvM := hv.1
    have hYv := hv.2.2.1
    norm_num [M] at *
    linarith only [hvM, hYv]
  have hCbar : 109 / 200 ≤ C - (1 - v - Y) := by linarith only [hC, hbhi]
  have hnum : 2289 / 12800 ≤ rho * (C - (1 - v - Y)) := by
    have h₁ := mul_le_mul hrho hCbar (by norm_num) (by have hr := hrho; norm_num [S] at hr; linarith only [hr] : 0 ≤ rho)
    norm_num [S] at h₁
    exact h₁
  have hden0 : 0 < (Q + 3 * S) * (u + 3 * S) := by positivity
  have hden : (Q + 3 * S) * (u + 3 * S) ≤ (9 / 16) ^ 2 := by
    have hu1 : u + 3 * S ≤ 9 / 16 := by norm_num [Q, S] at *; linarith only [huq]
    have h₁ := mul_le_mul (show Q + 3 * S ≤ 9 / 16 by norm_num) hu1 (by positivity)
      (by norm_num : (0 : ℝ) ≤ 9 / 16)
    nlinarith only [h₁]
  have hcoef : 0 ≤ -Y + rho * (C - (1 - v - Y)) / ((Q + 3 * S) * (u + 3 * S)) := by
    have h₁ := mul_le_mul hYbound hden hden0.le (by norm_num : (0 : ℝ) ≤ 851 / 1600)
    have h₂ : Y ≤ rho * (C - (1 - v - Y)) / ((Q + 3 * S) * (u + 3 * S)) :=
      (le_div_iff₀ hden0).2 (by norm_num [Q, S] at h₁ ⊢; nlinarith only [h₁, hnum])
    linarith only [h₂]
  have hid : phi Q (2 * Q) v Y - phi u (3 * Q - u) v Y =
      (Q - u) * (-Y + rho * (C - (1 - v - Y)) / ((Q + 3 * S) * (u + 3 * S))) := by
    dsimp [phi, rho, C, S, Q]
    field_simp (disch := norm_num; linarith only [hu0, hv0, hY1])
    ring
  have hn := mul_nonneg (sub_nonneg.2 huq) hcoef
  rw [← hid] at hn
  linarith only [hn]


private def gfun (u v : ℝ) : ℝ :=
  -((128 * u * v + 21) * (640 * u * v - 128 * u - 128 * v + 21)) /
    (4096 * (1 - 2 * u) * (1 - 2 * v))

private theorem phi_lower_edge {u v : ℝ} (hu0 : 0 < u) (hv0 : 0 < v) (hu : u ≤ Q) (hv : v ≤ Q) :
    phi u (2 * u) v (2 * v) = gfun u v := by
  have hu1 : 1 - 2 * u ≠ 0 := by norm_num [Q] at hu; linarith only [hu]
  have hv1 : 1 - 2 * v ≠ 0 := by norm_num [Q] at hv; linarith only [hv]
  dsimp [phi, gfun, S]
  field_simp [hu0, hv0, hu1, hv1]
  ring

private theorem gfun_increasing {u r v : ℝ} (hu : M ≤ u) (hur : u ≤ r)
    (hr : r ≤ Q) (hv : M ≤ v) (hvq : v ≤ Q) : gfun u v ≤ gfun r v := by
  have hu0 : 0 < u := by norm_num [M] at hu; linarith only [hu]
  have hr0 : 0 < r := hu0.trans_le hur
  have hv0 : 0 < v := by norm_num [M] at hv; linarith only [hv]
  have huq : u ≤ Q := hur.trans hr
  have hu1 : 0 < 1 - 2 * u := by norm_num [Q] at huq; linarith only [huq]
  have hr1 : 0 < 1 - 2 * r := by norm_num [Q] at hr; linarith only [hr]
  have hv1 : 0 < 1 - 2 * v := by norm_num [Q] at hvq; linarith only [hvq]
  let K := (u + r) / 2 - u * r
  have hK0 : 0 ≤ K := by
    have h₁ := mul_nonneg hu0.le (show 0 ≤ 1 - r by linarith only [hr1])
    have h₂ := mul_nonneg hr0.le (show 0 ≤ 1 - u by linarith only [hu1])
    dsimp [K]
    nlinarith only [h₁, h₂]
  have hKq : K ≤ Q * (1 - Q) := by
    have h₁ := mul_nonneg (sub_nonneg.2 huq) hr1.le
    have h₂ := mul_nonneg (sub_nonneg.2 hr) (show 0 ≤ 1 - 2 * Q by norm_num)
    dsimp [K]
    norm_num [Q] at *
    nlinarith only [h₁, h₂]
  let P := 16384 * K * v * (1 - 5 * v) + 8192 * v ^ 2 - 5376 * v + 903
  have hP : 0 < P := by
    by_cases hv5 : v ≤ 1 / 5
    · have h₁ := mul_nonneg (mul_nonneg hK0 hv0.le) (show 0 ≤ 1 - 5 * v by linarith only [hv5])
      have h₂ := mul_nonneg (sub_nonneg.2 hv5) (show 0 ≤ 5376 - 8192 * (v + 1 / 5) by linarith only [hv5])
      dsimp [P]
      nlinarith only [h₁, h₂]
    · have hv5' : 1 / 5 ≤ v := le_of_lt (lt_of_not_ge hv5)
      have h₁ := mul_le_mul_of_nonpos_right hKq
        (mul_nonpos_of_nonneg_of_nonpos hv0.le (show 1 - 5 * v ≤ 0 by linarith only [hv5']))
      have h₂ := mul_nonneg (sub_nonneg.2 hvq)
        (show 0 ≤ 22756 / 9 + 54412 / 9 * (v + Q) by positivity)
      dsimp [P]
      norm_num [Q] at h₁ h₂
      nlinarith only [h₁, h₂]
  have hid : gfun r v - gfun u v =
      (r - u) * P / (2048 * (1 - 2 * u) * (1 - 2 * r) * (1 - 2 * v)) := by
    dsimp [gfun, P, K]
    field_simp (disch := norm_num; nlinarith only [hu1, hr1, hv1, mul_pos hu1 hv1, mul_pos hr1 hv1])
    ring
  have hn : 0 ≤ gfun r v - gfun u v := by rw [hid]; positivity
  linarith only [hn]

private theorem phi_symm (u X v Y : ℝ) : phi u X v Y = phi v Y u X := by
  dsimp [phi]; ring

/-- Increasing the gap reciprocal until one of the two edges is met, and then
following the upper edge to its endpoint, leaves a maximum on the lower edge. -/
private theorem phi_reduce {u X v Y : ℝ} (hu : Domain u X) (hv : Domain v Y) :
    ∃ r : ℝ, M ≤ r ∧ r ≤ Q ∧ phi u X v Y ≤ phi r (2 * r) v Y := by
  let r := min (X / 2) (3 * Q - X)
  have hur : u ≤ r := le_min (by linarith only [hu.2.2.1]) (by linarith only [hu.2.2.2])
  have hrM : M ≤ r := hu.1.trans hur
  have hrQ : r ≤ Q := by
    have h₁ := min_le_left (X / 2) (3 * Q - X)
    have h₂ := min_le_right (X / 2) (3 * Q - X)
    change r ≤ X / 2 at h₁
    change r ≤ 3 * Q - X at h₂
    linarith only [h₁, h₂]
  have hrd : Domain r X := ⟨hrM, hrQ,
    by have h₁ := min_le_left (X / 2) (3 * Q - X); change r ≤ X / 2 at h₁; linarith only [h₁],
    by have h₂ := min_le_right (X / 2) (3 * Q - X); change r ≤ 3 * Q - X at h₂; linarith only [h₂]⟩
  have hstep := phi_increasing hu hrd hv hur
  by_cases he : X / 2 ≤ 3 * Q - X
  · have hr : r = X / 2 := min_eq_left he
    refine ⟨r, hrM, hrQ, ?_⟩
    have hX : X = 2 * r := by linarith only [hr]
    rwa [← hX]
  · have hr : r = 3 * Q - X := min_eq_right (le_of_not_ge he)
    have hX : X = 3 * Q - r := by linarith only [hr]
    refine ⟨Q, by norm_num, le_rfl, ?_⟩
    exact hstep.trans (by rw [hX]; exact phi_upper_edge hrM hrQ hv)

private theorem r6_scalar {u X v Y : ℝ} (hu : Domain u X) (hv : Domain v Y) :
    phi u X v Y < S := by
  obtain ⟨r, hrM, hrQ, h₁⟩ := phi_reduce hu hv
  have hrd : Domain r (2 * r) := ⟨hrM, hrQ, le_rfl, by linarith only [hrQ]⟩
  obtain ⟨t, htM, htQ, h₂⟩ := phi_reduce hv hrd
  rw [phi_symm] at h₂
  rw [phi_symm t] at h₂
  rw [phi_lower_edge (by norm_num [M] at hrM; linarith only [hrM])
    (by norm_num [M] at htM; linarith only [htM]) hrQ htQ] at h₂
  have h₃ := gfun_increasing hrM hrQ le_rfl htM htQ
  have h₄ : gfun Q t ≤ gfun Q Q := by
    have hsymm (a b : ℝ) : gfun a b = gfun b a := by dsimp [gfun]; ring
    rw [hsymm Q t]
    exact gfun_increasing htM htQ le_rfl (by norm_num) le_rfl
  have hlast : gfun Q Q < S := by norm_num [gfun, S, Q]
  exact lt_of_le_of_lt (h₁.trans (h₂.trans (h₃.trans h₄))) hlast


private theorem rho_numerator_pos {u X v Y : ℝ} (hu : Domain u X) (hv : Domain v Y) :
    0 < S + Y * (S / v - 1 + u + X) := by
  obtain ⟨hv0, hY0, hY3, -, -⟩ := dom_bounds hv
  have hsdiv : 12 / 25 ≤ S / v := by
    apply (le_div_iff₀ hv0).2
    have hvq := hv.2.1
    norm_num [S, Q] at *
    linarith only [hvq]
  have hbar : 1 - u - X ≤ 29 / 50 := by
    have huM := hu.1
    have hXu := hu.2.2.1
    norm_num [M] at *
    linarith only [huM, hXu]
  have h₁ := mul_nonneg (show 0 ≤ S / v - 1 + u + X + 1 / 10 by linarith only [hsdiv, hbar]) hY0.le
  norm_num [S] at *
  nlinarith only [h₁, hY3]

/-- The seven oriented areas of radial class R6 are incompatible with the
boundary budgets. No overlap assumption is needed. -/
theorem r6_area_false {a b c d e f g h x y : ℝ} (H : BoundaryBounds a b c d e f g h x y)
    (oAD : 7 / 64 ≤ sarea (x, y) (0, a) (1, d))
    (oDH : 7 / 64 ≤ sarea (x, y) (1, d) (0, h))
    (oGC : 7 / 64 ≤ sarea (x, y) (g, 1) (c, 0))
    (oCF : 7 / 64 ≤ sarea (x, y) (c, 0) (f, 1))
    (oEA : 7 / 64 ≤ sarea (x, y) (1, e) (0, a))
    (oFB : 7 / 64 ≤ sarea (x, y) (f, 1) (b, 0))
    (oBE : 7 / 64 ≤ sarea (x, y) (b, 0) (1, e)) : False := by
  obtain ⟨ha, hah, hh, hb, hbc, hc, hd, hde, he, hg, hgf, hf⟩ := H.hA
  let L := h - a
  let T := f - g
  let X := 1 - x
  let Y := y
  have hL : 0 < L := sub_pos.2 hah
  have hT : 0 < T := sub_pos.2 hgf
  have hX : 0 < X := sub_pos.2 H.hx1
  have hY : 0 < Y := H.hy0
  have hX1 : X < 1 := by dsimp [X]; linarith only [H.hx0]
  have hY1 : Y < 1 := H.hy1
  obtain ⟨u, huL⟩ : ∃ u : ℝ, u * L = S := ⟨S / L, div_mul_cancel₀ _ hL.ne'⟩
  obtain ⟨v, hvT⟩ : ∃ v : ℝ, v * T = S := ⟨S / T, div_mul_cancel₀ _ hT.ne'⟩
  have hu : 0 < u := pos_of_mul_pos_left (by rw [huL]; norm_num) hL.le
  have hv : 0 < v := pos_of_mul_pos_left (by rw [hvT]; norm_num) hT.le
  have hbu : u ≤ b := le_of_mul_le_mul_right (by rw [huL]; exact H.t1) hL
  have hgu : u ≤ g := le_of_mul_le_mul_right (by rw [huL]; exact H.t8) hL
  have hve : v ≤ 1 - e := le_of_mul_le_mul_right (by rw [hvT]; exact H.t6) hT
  have hvh : v ≤ 1 - h := le_of_mul_le_mul_right (by rw [hvT]; exact H.t7) hT
  have huM : M ≤ u := by
    have h₁ := mul_le_mul_of_nonneg_left H.gL hu.le
    norm_num [S, M] at huL ⊢
    nlinarith only [huL, h₁]
  have hvM : M ≤ v := by
    have h₁ := mul_le_mul_of_nonneg_left H.gT hv.le
    norm_num [S, M] at hvT ⊢
    nlinarith only [hvT, h₁]
  simp only [sarea] at oAD oDH oGC oCF oEA oFB oBE
  have hLX : 2 * S ≤ L * X := by dsimp [L, X, S]; nlinarith only [oAD, oDH]
  have hTY : 2 * S ≤ T * Y := by dsimp [T, Y, S]; nlinarith only [oGC, oCF]
  have hXu : 2 * u ≤ X := by
    apply le_of_mul_le_mul_right (a := L) _ hL
    nlinarith only [huL, hLX]
  have hYv : 2 * v ≤ Y := by
    apply le_of_mul_le_mul_right (a := T) _ hT
    nlinarith only [hvT, hTY]
  let delta := b - u
  let eps := 1 - v - e
  have hdelta : 0 ≤ delta := sub_nonneg.2 hbu
  have heps : 0 ≤ eps := by dsimp [eps]; linarith only [hve]
  have hV₁ : S ≤ 1 - v - Y - L * X - eps * (1 - X) := by
    have h₁ := mul_nonneg (show 0 ≤ 1 - v - h by linarith only [hvh]) hX.le
    dsimp [S, Y, L, eps, X] at *
    nlinarith only [oEA, h₁]
  have hV₂ : S ≤ 1 - u - X - T * Y - delta * (1 - Y) := by
    have h₁ := mul_nonneg (sub_nonneg.2 hgu) hY.le
    dsimp [S, Y, T, delta, X] at *
    nlinarith only [oFB, h₁]
  have hXhi : X ≤ 3 * Q - u := by
    have h₁ := mul_nonneg hdelta (sub_pos.2 hY1).le
    norm_num [Q, S] at *
    linarith only [hV₂, hTY, h₁]
  have hYhi : Y ≤ 3 * Q - v := by
    have h₁ := mul_nonneg heps (sub_pos.2 hX1).le
    norm_num [Q, S] at *
    linarith only [hV₁, hLX, h₁]
  have hud : Domain u X := ⟨huM, by linarith only [hXu, hXhi], hXu, hXhi⟩
  have hvd : Domain v Y := ⟨hvM, by linarith only [hYv, hYhi], hYv, hYhi⟩
  have hLu : S / u = L := (div_eq_iff hu.ne').2 (by nlinarith only [huL])
  have hTv : S / v = T := (div_eq_iff hv.ne').2 (by nlinarith only [hvT])
  let rho := x - b
  let tau := e - y
  let A := S + Y * (S / v - 1 + u + X)
  let B := S + X * (S / u - 1 + v + Y)
  have hA : 0 < A := rho_numerator_pos hud hvd
  have hB : 0 < B := rho_numerator_pos hvd hud
  have hArho : A ≤ rho * (1 - Y) := by
    dsimp [A]; rw [hTv]
    dsimp [rho, X, Y, delta] at *
    nlinarith only [hV₂]
  have hBtau : B ≤ tau * (1 - X) := by
    dsimp [B]; rw [hLu]
    dsimp [tau, X, Y, eps] at *
    nlinarith only [hV₁]
  have hrho : 0 < rho := pos_of_mul_pos_left (hA.trans_le hArho) (sub_pos.2 hY1).le
  have htau : 0 < tau := pos_of_mul_pos_left (hB.trans_le hBtau) (sub_pos.2 hX1).le
  have hprod : A * B ≤ rho * tau * ((1 - X) * (1 - Y)) := by
    have h₁ := mul_le_mul hArho hBtau hB.le (mul_nonneg hrho.le (sub_pos.2 hY1).le)
    nlinarith only [h₁]
  have harea : S ≤ X * Y - rho * tau := by
    dsimp [rho, tau, X, Y, S]
    nlinarith only [oBE]
  have hphi : S ≤ phi u X v Y := by
    have h₁ := (div_le_iff₀ (mul_pos (sub_pos.2 hX1) (sub_pos.2 hY1))).2 hprod
    change A * B / ((1 - X) * (1 - Y)) ≤ rho * tau at h₁
    dsimp [phi]
    change S ≤ X * Y - A * B / ((1 - X) * (1 - Y))
    exact harea.trans (sub_le_sub_left h₁ (X * Y))
  exact (r6_scalar hud hvd).not_ge hphi

end Heilbronn.Nine.EightBoundary
