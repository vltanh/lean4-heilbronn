module

public import Heilbronn.Common.Config

/-!
# Corner cuts by a central cross pair

Section 3 of `n10/hand/OPPOSITE_CORNERS.md`. The two interior points lie
on opposite sides of the occupied diagonal. A line cutting off the occupied
corner would force a reciprocal-product inequality that contradicts the
contact bounds from Section 2.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OppositeCorners

private theorem le_root_of_sq_le {u v : ℝ} (hv : 0 ≤ v) (hu : u^2 ≤ v^2) : u ≤ v :=
  le_of_sq_le_sq hu hv

/-- The central cross pair cannot cut off the lower-left occupied corner.
The last four inequalities are the directed clearances at the two side
contacts and at the two opposite anchor lines. -/
theorem central_cross_cut_false {h b f d x y u v : ℝ}
    (hh : 0 < h) (hh₁ : h < 89 / 100) (hb : 0 < b) (hb₁ : b < 89 / 100)
    (hf : 11 / 100 < f) (hf₁ : f < 1) (hd : 11 / 100 < d) (hd₁ : d < 1)
    (hx : 0 ≤ x) (hv : 0 ≤ v) (hxy : x < y) (hvu : v < u)
    (hupper : 93 / 1000 ≤ x - f * y) (hlower : 93 / 1000 ≤ v - d * u)
    (hH : 93 / 1000 ≤ h * (u - x) + x * v - u * y)
    (hB : 93 / 1000 ≤ b * (y - v) + x * v - u * y) : False := by
  let s : ℝ := 93 / 1000
  have hs : 0 < s := by norm_num [s]
  change s ≤ x - f*y at hupper
  change s ≤ v - d*u at hlower
  change s ≤ h*(u-x) + x*v - u*y at hH
  change s ≤ b*(y-v) + x*v - u*y at hB
  have hf₀ : 0 < f := by linarith
  have hd₀ : 0 < d := by linarith
  have hy : 0 < y := hx.trans_lt hxy
  have hu : 0 < u := hv.trans_lt hvu
  have hx' : 0 < x := by linarith only [hupper, hs, mul_pos hf₀ hy]
  have hv' : 0 < v := by linarith only [hlower, hs, mul_pos hd₀ hu]
  have hX0 : 0 < x*v := mul_pos hx' hv'
  have hY0 : 0 < y*u := mul_pos hy hu
  have hXY : x*v < y*u :=
    (mul_lt_mul_of_pos_right hxy hv').trans (mul_lt_mul_of_pos_left hvu hy)
  let X := Real.sqrt (x*v)
  let Y := Real.sqrt (y*u)
  let J := Real.sqrt (h*b)
  let r := Real.sqrt (f*d)
  let z := Y-X
  have hX : 0 < X := Real.sqrt_pos.mpr hX0
  have hY : 0 < Y := Real.sqrt_pos.mpr hY0
  have hJ : 0 < J := Real.sqrt_pos.mpr (mul_pos hh hb)
  have hr : 0 < r := Real.sqrt_pos.mpr (mul_pos hf₀ hd₀)
  have hX₂ : X^2 = x*v := Real.sq_sqrt hX0.le
  have hY₂ : Y^2 = y*u := Real.sq_sqrt hY0.le
  have hJ₂ : J^2 = h*b := Real.sq_sqrt (mul_pos hh hb).le
  have hr₂ : r^2 = f*d := Real.sq_sqrt (mul_pos hf₀ hd₀).le
  have hz : 0 < z := sub_pos.mpr (Real.sqrt_lt_sqrt hX0.le hXY)
  have hrh : r < 1 := by
    apply lt_of_not_ge
    intro hbad
    have he := mul_lt_mul hf₁ hd₁.le hd₀ (by norm_num : (0 : ℝ) ≤ 1)
    have hrr := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hbad 2
    nlinarith only [he, hrr, hr₂]
  have hrl : 11 / 100 < r := by
    apply lt_of_not_ge
    intro hbad
    have he := mul_lt_mul hf hd.le (by norm_num : (0 : ℝ) < 11/100) hf₀.le
    have hrr := pow_le_pow_left₀ hr.le hbad 2
    nlinarith only [he, hrr, hr₂]
  have hJh : J < 89 / 100 := by
    apply lt_of_not_ge
    intro hbad
    have he := mul_lt_mul hh₁ hb₁.le hb (by norm_num : (0 : ℝ) ≤ 89/100)
    have hjj := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 89/100) hbad 2
    nlinarith only [he, hjj, hJ₂]
  have ham₁ : 2*(r*Y) ≤ f*y+d*u := by
    apply le_root_of_sq_le (by positivity)
    have e : (r*Y)^2 = (f*y)*(d*u) := by rw [mul_pow, hr₂, hY₂]; ring
    nlinarith only [e, sq_nonneg (f*y-d*u), show (2*(r*Y))^2 = 4*(r*Y)^2 by ring]
  have hprod : (f*y+s)*(d*u+s) ≤ x*v :=
    mul_le_mul (by linarith only [hupper]) (by linarith only [hlower]) (by positivity) hx
  have hsep : r*Y+s ≤ X := by
    apply le_root_of_sq_le hX.le
    have h := mul_le_mul_of_nonneg_left ham₁ hs.le
    have e : (r*Y)^2 = (f*y)*(d*u) := by rw [mul_pow, hr₂, hY₂]; ring
    have e' : (r*Y+s)^2 = (r*Y)^2 + s*(2*(r*Y)) + s^2 := by ring
    nlinarith only [hprod, hX₂, h, e, e']
  have ham₂ : 2*(X*Y) ≤ x*y+u*v := by
    apply le_root_of_sq_le (by positivity)
    have e : (X*Y)^2 = (x*y)*(u*v) := by rw [mul_pow, hX₂, hY₂]; ring
    nlinarith only [e, sq_nonneg (x*y-u*v), show (2*(X*Y))^2 = 4*(X*Y)^2 by ring]
  have hbox : (u-x)*(y-v) ≤ z^2 := by
    unfold z
    nlinarith only [ham₂, hX₂, hY₂]
  have hclear : 0 < s+y*u-x*v := by linarith only [hXY, hs]
  have hcross : (s+y*u-x*v)^2 ≤ (h*(u-x))*(b*(y-v)) := by
    rw [pow_two]
    exact mul_le_mul (by linarith only [hH]) (by linarith only [hB]) hclear.le
      (hclear.le.trans (by linarith only [hH]))
  have hgap : s+y*u-x*v ≤ J*z := by
    apply le_root_of_sq_le (mul_pos hJ hz).le
    have hb := mul_le_mul_of_nonneg_left hbox (mul_nonneg hh.le hb.le)
    rw [mul_pow, hJ₂]
    linarith only [hcross, hb]
  have hgap' : s ≤ z*(J-X-Y) := by
    dsimp [z]
    nlinarith only [hgap, hX₂, hY₂]
  have hXlim : r*z+s ≤ (1-r)*X := by dsimp [z]; linarith only [hsep]
  have hXsum : (1+r)*z+2*s ≤ (1-r)*(X+Y) := by dsimp [z] at *; linarith only [hXlim]
  have hr' : 0 < 1-r := sub_pos.mpr hrh
  have hq : s * (1-r) ≤ z * ((1-r)*J - 2*s - (1+r)*z) := by
    have a := mul_le_mul_of_nonneg_left hgap' hr'.le
    have b := mul_le_mul_of_nonneg_right hXsum hz.le
    linarith only [a,b]
  let A := (1+r)/(1-r)
  let B := J - 2*s/(1-r)
  have hA : 0 < A := div_pos (by positivity) hr'
  have hdiv : s ≤ z*(B-A*z) := by
    apply le_of_mul_le_mul_right _ hr'
    have e : z * (B - A*z) * (1-r) = z * ((1-r)*J - 2*s - (1+r)*z) := by
      dsimp [A,B]
      field_simp
    rwa [e]
  have hB₀ : 0 < B := by
    have hp := pos_of_mul_pos_right (hs.trans_le hdiv) hz.le
    have ha := mul_pos hA hz
    linarith only [hp, ha]
  have hdisc : 4*A*s ≤ B^2 := by
    have hm := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ 4*A by positivity)
    nlinarith only [hm, sq_nonneg (2*A*z-B)]
  have hAmin : 111 / 89 ≤ A := by
    unfold A
    rw [le_div_iff₀ hr']
    linarith only [hrl]
  have hBmax : B < 89/100 - 2*s/(89/100) := by
    have hrle : 1-r ≤ 89/100 := by linarith only [hrl]
    have hdiv' := div_le_div_of_nonneg_left (show 0 ≤ 2*s by positivity) hr' hrle
    unfold B
    linarith only [hJh,hdiv']
  have hD := mul_le_mul_of_nonneg_right hAmin (show 0 ≤ 4*s by positivity)
  have hsq := pow_le_pow_left₀ hB₀.le hBmax.le 2
  dsimp [s] at hD hdisc hsq
  nlinarith only [hD, hdisc, hsq]

/-- A central cross pair cannot cut off either of the occupied corners.
`P` is above the diagonal and `Q` below it. The absolute area hypotheses
are exactly the determinants of the pair with the four side contacts. -/
theorem central_cross_corner_signs {h b f d : ℝ} {P Q : Point}
    (hh : 11 / 100 < h) (hh₁ : h < 89 / 100)
    (hb : 11 / 100 < b) (hb₁ : b < 89 / 100)
    (hf : 11 / 100 < f) (hf₁ : f < 89 / 100)
    (hd : 11 / 100 < d) (hd₁ : d < 89 / 100)
    (hP : P ∈ unitSquare) (hQ : Q ∈ unitSquare) (hp : P.1 < P.2) (hq : Q.2 < Q.1)
    (pAF : 93 / 1000 ≤ P.1 - f * P.2) (pEH : 93 / 1000 ≤ h * (1-P.1) - (P.2-P.1))
    (qAD : 93 / 1000 ≤ Q.2 - d * Q.1) (qEB : 93 / 1000 ≤ b * (1-Q.2) - (Q.1-Q.2))
    (aH : 93 / 1000 ≤ |sarea (0,h) P Q|) (aB : 93 / 1000 ≤ |sarea (b,0) P Q|)
    (aF : 93 / 1000 ≤ |sarea (f,1) P Q|) (aD : 93 / 1000 ≤ |sarea (1,d) P Q|) :
    (sarea (0,h) P Q < 0 ∨ sarea (b,0) P Q < 0) ∧
      (0 < sarea (f,1) P Q ∨ 0 < sarea (1,d) P Q) := by
  constructor
  · by_contra! hn
    rw [abs_of_nonneg hn.1] at aH
    rw [abs_of_nonneg hn.2] at aB
    apply central_cross_cut_false (by linarith only [hh]) hh₁ (by linarith only [hb]) hb₁
      hf (by linarith only [hf₁]) hd (by linarith only [hd₁]) hP.1 hQ.2.2.1 hp hq pAF qAD
    · unfold sarea at aH
      linarith only [aH]
    · unfold sarea at aB
      linarith only [aB]
  · by_contra! hn
    rw [abs_of_nonpos hn.1] at aF
    rw [abs_of_nonpos hn.2] at aD
    -- Apply the lower-left exclusion to the half-turn, exchanging the upper
    -- and lower labels. The two E-side clearances become A-side clearances.
    apply central_cross_cut_false (h := 1-d) (b := 1-f) (f := 1-b) (d := 1-h)
      (x := 1-Q.1) (y := 1-Q.2) (u := 1-P.1) (v := 1-P.2)
      (by linarith only [hd₁]) (by linarith only [hd]) (by linarith only [hf₁])
      (by linarith only [hf]) (by linarith only [hb₁]) (by linarith only [hb])
      (by linarith only [hh₁]) (by linarith only [hh])
      (sub_nonneg.mpr hQ.2.1) (sub_nonneg.mpr hP.2.2.2)
      (by linarith only [hq]) (by linarith only [hp])
      (by linarith only [qEB]) (by linarith only [pEH])
    · unfold sarea at aD
      linarith only [aD]
    · unfold sarea at aF
      linarith only [aF]

end Heilbronn.Ten.OppositeCorners
