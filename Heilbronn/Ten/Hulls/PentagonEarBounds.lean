module

public import Heilbronn.Common.Config

/-! Support products with three separate ear floors and a diagonal gap. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.PentagonSupport

private theorem cross_pair {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2*u*v ≤ a*(v^2/b)+b*(u^2/a) := by
  apply (mul_le_mul_iff_left₀ (mul_pos ha hb)).mp
  have he : (a*(v^2/b)+b*(u^2/a))*(a*b) = (a*v)^2+(b*u)^2 := by
    field_simp [ha.ne',hb.ne']
  rw [he]
  nlinarith only [sq_nonneg (a*v-b*u)]

private theorem square_of_roots_le {a b c x y z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : x^2/a+y^2/b+z^2/c ≤ 1) : (x+y+z)^2 ≤ a+b+c := by
  have hA : a*(x^2/a) = x^2 := by field_simp [ha.ne']
  have hB : b*(y^2/b) = y^2 := by field_simp [hb.ne']
  have hC : c*(z^2/c) = z^2 := by field_simp [hc.ne']
  have hM := mul_le_mul_of_nonneg_left h (add_nonneg (add_nonneg ha.le hb.le) hc.le)
  nlinarith only [hA,hB,hC,hM,cross_pair (u := x) (v := y) ha hb,
    cross_pair (u := x) (v := z) ha hc,cross_pair (u := y) (v := z) hb hc]

/-- The support factor with individual lower bounds on the square roots
of the three ear areas. -/
theorem ear_product_bound {A B C D E : Point} (h : IsConvexPolygon ![A,B,C,D,E])
    {u v w g : ℝ} (hU : u^2 ≤ sarea A B C) (hV : v^2 ≤ sarea B C D) (hW : w^2 ≤ sarea C D E)
    (hg : 0 ≤ g)
    (hgap : 0 < sarea A B E-sarea A B D → g ≤ sarea A B E-sarea A B D) :
    ((u+v+w)^2+g)*(sarea A B E-sarea A B D) ≤ sarea A B E*sarea A D E := by
  let x := sarea A B E
  let y := sarea A D E
  let δ := x-sarea A B D
  let p := x-δ
  let q := y-δ
  let r := p*q/δ
  have hx : 0 < x := h 0 1 4 (by decide) (by decide)
  have hy : 0 < y := h 0 3 4 (by decide) (by decide)
  change ((u+v+w)^2+g)*δ ≤ x*y
  by_cases hd : 0 < δ
  swap
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hd)).trans (mul_nonneg hx.le hy.le)
  have hp : 0 < p := by
    have hz : 0 < sarea A B D := h 0 1 3 (by decide) (by decide)
    dsimp [p,δ]
    linarith only [hz]
  have hq : 0 < q := by
    have hz : 0 < sarea B D E := h 1 3 4 (by decide) (by decide)
    have he : q = sarea B D E := by dsimp [q,δ,x,y,sarea]; ring
    rwa [he]
  have hr : 0 < r := div_pos (mul_pos hp hq) hd
  have hEars : q*sarea A B C+δ*sarea B C D+p*sarea C D E = p*q := by
    dsimp [p,q,δ,x,y,sarea]
    ring
  have hWeighted : q*u^2+δ*v^2+p*w^2 ≤ p*q := by
    linarith only [hEars,mul_le_mul_of_nonneg_left hU hq.le,
      mul_le_mul_of_nonneg_left hV hd.le,mul_le_mul_of_nonneg_left hW hp.le]
  have hSmall : u^2/p+v^2/r+w^2/q ≤ 1 := by
    apply (mul_le_mul_iff_left₀ (mul_pos hp hq)).mp
    rw [one_mul]
    calc
      _ = q*u^2+δ*v^2+p*w^2 := by
        dsimp only [r]
        field_simp [hp.ne',hq.ne',hd.ne']
      _ ≤ _ := hWeighted
  have hRoot := mul_le_mul_of_nonneg_right (square_of_roots_le hp hr hq hSmall) hd.le
  have hEq : (p+r+q)*δ = x*y-δ^2 := by
    dsimp only [r]
    rw [add_mul,add_mul,div_mul_cancel₀ _ hd.ne']
    dsimp only [p,q]
    ring
  rw [hEq] at hRoot
  have hg' := mul_le_mul_of_nonneg_right (hgap hd) hd.le
  nlinarith only [hRoot,hg']

end Heilbronn.Ten.PentagonSupport
