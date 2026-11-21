module

public import Heilbronn.Ten.Hulls.PentagonOccupancy

/-! The strengthened support bound for a pentagon with two interior points. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.PentagonSupport

open Nine.RadialCatalogue (InPolygon)

private theorem reciprocal_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 2 ≤ a/b+b/a := by
  apply (mul_le_mul_iff_left₀ (mul_pos ha hb)).mp
  have he : (a/b+b/a)*(a*b) = a^2+b^2 := by
    field_simp [ha.ne',hb.ne']
  rw [he]
  nlinarith only [sq_nonneg (a-b)]

private theorem area_minus_delta {p q d s U V W : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hd : 0 < d) (hs : 0 < s) (hU : s ≤ U) (hV : s ≤ V) (hW : s ≤ W)
    (hEars : q*U+d*V+p*W = p*q) : 9*s ≤ p+q+p*q/d := by
  let r := p*q/d
  have hr : 0 < r := div_pos (mul_pos hp hq) hd
  have hfloor : s*(p+q+d) ≤ p*q := by
    nlinarith only [hEars,mul_le_mul_of_nonneg_left hU hq.le,mul_le_mul_of_nonneg_left hV hd.le,
      mul_le_mul_of_nonneg_left hW hp.le]
  have hsmall : s*(1/p+1/q+1/r) ≤ 1 := by
    apply (mul_le_mul_iff_left₀ (mul_pos hp hq)).mp
    rw [one_mul]
    calc
      _ = s*(p+q+d) := by
        dsimp [r]
        field_simp [hp.ne',hq.ne',hd.ne']
        ring
      _ ≤ _ := hfloor
  have hCS : 9 ≤ (p+q+r)*(1/p+1/q+1/r) := by
    have hid : (p+q+r)*(1/p+1/q+1/r) = 3+(p/q+q/p)+(p/r+r/p)+(q/r+r/q) := by
      field_simp [hp.ne',hq.ne',hr.ne']
      ring
    rw [hid]
    linarith only [reciprocal_pair hp hq,reciprocal_pair hp hr,reciprocal_pair hq hr]
  have hsCS := mul_le_mul_of_nonneg_left hCS hs.le
  have hC := mul_le_mul_of_nonneg_left hsmall (add_nonneg (add_nonneg hp.le hq.le) hr.le)
  change 9*s ≤ p+q+r
  linarith only [hsCS,hC]

private theorem product_bound_of_area {A B C D E : Point} {s : ℝ} (hs : 0 < s)
    (h : IsConvexPolygon ![A,B,C,D,E]) (hU : s ≤ sarea A B C) (hV : s ≤ sarea B C D)
    (hW : s ≤ sarea C D E)
    (hTotal : 9*s ≤ sarea A B C+sarea A C D+sarea A D E) :
    (1137/100)*s*(sarea A B E-sarea A B D) ≤ sarea A B E*sarea A D E := by
  let x := sarea A B E
  let y := sarea A D E
  let d := x-sarea A B D
  let p := x-d
  let q := y-d
  let U := sarea A B C
  let V := sarea B C D
  let W := sarea C D E
  let T := sarea A B C+sarea A C D+sarea A D E
  have hx : 0 < x := h 0 1 4 (by decide) (by decide)
  have hy : 0 < y := h 0 3 4 (by decide) (by decide)
  change (1137/100)*s*d ≤ x*y
  by_cases hd : 0 < d
  swap
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hd)).trans
      (mul_nonneg hx.le hy.le)
  have hp : 0 < p := by
    have hz : 0 < sarea A B D := h 0 1 3 (by decide) (by decide)
    dsimp [p,d]
    linarith only [hz]
  have hq : 0 < q := by
    have hz : 0 < sarea B D E := h 1 3 4 (by decide) (by decide)
    have he : q = sarea B D E := by dsimp [q,d,x,y,sarea]; ring
    rwa [he]
  have hEars : q*U+d*V+p*W = p*q := by dsimp [q,p,U,V,W,d,x,y,sarea]; ring
  have hAll : x*y = d*T+q*U+p*W := by dsimp [q,p,T,U,W,d,x,y,sarea]; ring
  by_cases hsmall : d^2 ≤ (457/1000)^2*(x*y)
  · have hsum : (2000/457)*d ≤ x+y := by
      apply le_of_sq_le_sq _ (add_nonneg hx.le hy.le)
      nlinarith only [hsmall,sq_nonneg (x-y)]
    have hBudget : d*(9*s)+q*s+p*s ≤ x*y := by
      rw [hAll]
      nlinarith only [mul_le_mul_of_nonneg_left hTotal hd.le,mul_le_mul_of_nonneg_left hU hq.le,
        mul_le_mul_of_nonneg_left hW hp.le]
    have hdiff : (7+2000/457 : ℝ)*s*d ≤ x*y := by
      dsimp [p,q] at hBudget
      nlinarith only [hBudget,mul_le_mul_of_nonneg_right hsum hs.le]
    have hCompare := mul_le_mul_of_nonneg_right
      (by norm_num : (1137/100 : ℝ) ≤ 7+2000/457) (mul_nonneg hs.le hd.le)
    linarith only [hdiff,hCompare]
  · have hBase := area_minus_delta hp hq hd hs hU hV hW hEars
    have h₁ := mul_le_mul_of_nonneg_right hBase hd.le
    have h₂ : (p+q+p*q/d)*d = x*y-d^2 := by
      rw [add_mul,div_mul_cancel₀ _ hd.ne']
      dsimp only [p,q]
      ring
    rw [h₂] at h₁
    nlinarith only [h₁,le_of_lt (not_le.mp hsmall),mul_nonneg hs.le hd.le]

/-- Two interior points raise the coefficient of the pentagon support product
from eleven to 1137/100 times the doubled clearance. -/
theorem occupied_product_bound {A B C D E P Q : Point} {s : ℝ} (hs : 0 < s)
    (h : IsConvexPolygon ![A,B,C,D,E])
    (hP : InPolygon ![A,B,C,D,E] P) (hQ : InPolygon ![A,B,C,D,E] Q)
    (hm : s/2 ≤ minTriangleArea ![A,B,C,D,E,P,Q]) :
    (1137/100)*s*(sarea A B E-sarea A B D) ≤ sarea A B E*sarea A D E := by
  have hcfg : Fin.append ![A,B,C,D,E] ![P,Q] = ![A,B,C,D,E,P,Q] := by funext i; fin_cases i <;> rfl
  have hArea := PentagonOccupancy.two_occupants hs h hP hQ (by rwa [hcfg])
  have hs' : 0 < s/2 := by positivity
  have hU' := sarea_ge_of_le_min_of_pos hs' hm 0 1 2 (h 0 1 2 (by decide) (by decide))
  have hV' := sarea_ge_of_le_min_of_pos hs' hm 1 2 3 (h 1 2 3 (by decide) (by decide))
  have hW' := sarea_ge_of_le_min_of_pos hs' hm 2 3 4 (h 2 3 4 (by decide) (by decide))
  change 2*(s/2) ≤ sarea A B C at hU'
  change 2*(s/2) ≤ sarea B C D at hV'
  change 2*(s/2) ≤ sarea C D E at hW'
  exact product_bound_of_area hs h (by linarith only [hU']) (by linarith only [hV'])
    (by linarith only [hW']) hArea

end Heilbronn.Ten.PentagonSupport
